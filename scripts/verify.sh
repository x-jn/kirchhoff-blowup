#!/bin/sh
# Acceptance in a trusted checkout with a populated Mathlib cache.
# Default mode includes both independent numerical integrations.
set -eu
cd "$(dirname "$0")/.."
case "${1:-}" in
    "") regression=yes ;;
    --lean-only) regression=no ;;
    *) echo "Usage: sh scripts/verify.sh [--lean-only]" >&2; exit 64 ;;
esac
[ "$#" -le 1 ] || exit 64
mkdir -p .build
out=$(mktemp -d .build/check.XXXXXXXX)
printf 'Verification files in %s\n' "$out"
if [ "$regression" = yes ]; then
    sh regression/all.sh --output "$out/tables"
    python3 -I -B scripts/gen_nodes.py --check
    python3 -I -B scripts/gen_table.py --check --first "$out/tables/first-dump" \
        --dump "$out/tables/second-dump"
    python3 -I -B scripts/gen_flights.py --check --reference "$out/tables/second-dump"
fi
lake build
lake env lean -j1 Acceptance.lean > "$out/acceptance.log" 2>&1 || {
    cat "$out/acceptance.log" >&2
    exit 1
}
grep 'depends on axioms' "$out/acceptance.log"
python3 -I -B scripts/audit.py --require-target \
    --require Kirchhoff.strengthened_blowup --require Kirchhoff.physical_blowup \
    --require Kirchhoff.bounded_law_blowup --require Kirchhoff.boundedLaw_without_blowup \
    --require Kirchhoff.Certificate.allRows --require Kirchhoff.Second.weak_iff_hilbertWeak \
    --require Kirchhoff.approximation_and_obstruction --require Kirchhoff.two_mode_separation \
    --require Kirchhoff.Second.Separation.nonuniform --require Kirchhoff.Second.Separation.noHolder \
    --require Kirchhoff.RealModes.modal_blowup --require Kirchhoff.spectral_blowup \
    --require Kirchhoff.Domains.dirichlet_frequency_cover --require Kirchhoff.dirichlet_spectral_blowup \
    --require Kirchhoff.Domains.DirichletBasis.exists_regular --require Kirchhoff.domain_blowup \
    > "$out/inventory.tsv"
python3 -I -B scripts/print_axioms.py --inventory "$out/inventory.tsv" --output "$out/axioms.log"
sh scripts/paranoid.sh "$out"
