param([switch]$Offline)
$ErrorActionPreference = 'Stop'
Push-Location -LiteralPath (Split-Path -Parent $PSScriptRoot)
try {
    $before = (Get-FileHash -LiteralPath lake-manifest.json -Algorithm SHA256).Hash
    $lock = Get-Content -LiteralPath lake-manifest.json -Raw | ConvertFrom-Json
    $mathlib = @($lock.packages | Where-Object { $_.name -eq 'mathlib' })
    if ($mathlib.Count -ne 1 -or $mathlib[0].rev -ne 'f897ebcf72cd16f89ab4577d0c826cd14afaafc7') {
        throw 'Unexpected Mathlib revision in lake-manifest.json'
    }
    $toolchain = (Get-Content -LiteralPath lean-toolchain -Raw).Trim()
    $leanVersion = (& lean --version | Out-String).Trim()
    if ($LASTEXITCODE -ne 0) { throw 'Lean is unavailable' }
    if ($toolchain -ne 'leanprover/lean4:v4.24.0' -or $leanVersion -notlike 'Lean (version 4.24.0,*') {
        throw "Toolchain mismatch. Found $toolchain and $leanVersion"
    }
    Write-Output $leanVersion
    $files = @(Get-ChildItem -LiteralPath RationalDistance -File -Recurse -Filter '*.lean') +
        @(Get-ChildItem -LiteralPath . -File -Filter '*.lean')
    $holes = $files | Select-String -Pattern '\b(sorry|admit|sorryAx)\b'
    if ($holes) { $holes; throw 'Proof placeholder found' }
    $declarations = @($files | Select-String -Pattern '^\s*(?:private\s+|public\s+)?axiom\b')
    $unexpected = @($declarations | Where-Object { $_.Filename -ne 'WithExternal.lean' })
    if ($unexpected.Count -or $declarations.Count -ne 12) {
        $declarations
        throw 'The 12 external declarations must occur only in WithExternal.lean'
    }
    if (-not $Offline) {
        & lake exe cache get
        if ($LASTEXITCODE -ne 0) { throw 'Mathlib cache download failed' }
    }
    & lake build RationalDistance RationalDistance.Audit WithExternal
    if ($LASTEXITCODE -ne 0) { throw 'Lake build failed' }
    foreach ($audit in 'Audit.lean', 'AuditExternal.lean') {
        & lake env lean -DautoImplicit=false $audit
        if ($LASTEXITCODE -ne 0) { throw "$audit failed" }
    }
    $after = (Get-FileHash -LiteralPath lake-manifest.json -Algorithm SHA256).Hash
    if ($after -ne $before) { throw 'lake-manifest.json changed during verification' }
    Write-Output "PASS. Checked $($files.Count) Lean sources, both axiom audits and the lockfile."
}
finally {
    Pop-Location
}
