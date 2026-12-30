#!/usr/bin/env bash
set -euo pipefail
base="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
upstream="${1:?pass path to checked out cslib-frontier}"
cd "$upstream"
test "$(git rev-parse HEAD)" = 950a404e5257ead9e8741f16eb69efce585e7c0e
test "$(git hash-object CslibFrontier/Logics/Propositional/CNF/SelectorCache.lean)" = c4cdb771cb01a510b1872f0cf1723a8e3731d8d0
test "$(git hash-object CslibFrontier/Logics/Propositional/CNF/SelectorResidual.lean)" = 04573c60f471bb257c4bcf73e177a0ff28f28c69
test "$(cat lean-toolchain)" = leanprover/lean4:v4.37.0
printf '=== pinned source ===\n'; git rev-parse HEAD
printf '=== candidate sha256 ===\n'; sha256sum "$base/SelectorCacheBounds.lean"
lean --version
# Get standard public Mathlib build cache, using exact dependency pins from the checkout.
lake exe cache get
lake build CslibFrontier.Logics.Propositional.CNF.SelectorCache
# Trust level zero; a failing elaboration or proof is a failing job. Never claim a pass from fixtures.
lake env lean -t 0 -DwarningAsError=true "$base/SelectorCacheBounds.lean" 2>&1 | tee /tmp/selector-cache-axioms.log
audit_axioms() {
python3 - "$1" <<'PY2'
import re,sys
s=open(sys.argv[1]).read()
expected={'card_ge_three_pow','card_ge_binary_tree','complete_witness','universal_witness','existential_witness'}
seen={}
for name, body in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", s, flags=re.S):
    short=name.rsplit('.',1)[-1]
    if short in expected:
        seen[short]=set(x.strip() for x in body.split(',') if x.strip())
for name in re.findall(r"'([^']+)' does not depend on any axioms",s):
    short=name.rsplit('.',1)[-1]
    if short in expected:
        seen[short]=set()
assert set(seen)==expected, f'missing audit: {expected-set(seen)}'
allowed={'propext','Classical.choice','Quot.sound'}
assert all(x<=allowed for x in seen.values()), seen
print('PASS: exact Lean proof and axiom checks for all five declared audit targets:',seen)
PY2
}
audit_axioms /tmp/selector-cache-axioms.log
# Validate the exact integrated module on the same pinned upstream checkout.
printf '=== integrated SelectorCache sha256 ===\n'
sha256sum "$base/SelectorCache.integrated.lean"
cp "$base/SelectorCache.integrated.lean" CslibFrontier/Logics/Propositional/CNF/SelectorCache.lean
lake env lean -t 0 -DwarningAsError=true CslibFrontier/Logics/Propositional/CNF/SelectorCache.lean 2>&1 | tee /tmp/selector-cache-integrated-axioms.log
audit_axioms /tmp/selector-cache-integrated-axioms.log

# Compile the integrated module as an importable dependency and validate its public surface.
lake build CslibFrontier.Logics.Propositional.CNF.SelectorCache
printf '=== public client sha256 ===\n'
sha256sum "$base/SelectorCacheClient.lean"
lake env lean -t 0 -DwarningAsError=true "$base/SelectorCacheClient.lean"
printf 'PASS: ordinary-import public client\n'
