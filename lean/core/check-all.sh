#!/bin/zsh
# Context (true and complete): pure mathematics; compiles the Lean files of this project one by one.
cd "${0:A:h}"
lake clean lean-core
fail=0
for m in Contraction Pair Local Minimal Orders Nerve Whitney Glue GlueBound Collation CollationII \
         CollationIII GridHomotopy Forms Criterion Telescope HodgeTools SenMain HauselOdd HauselEven CorootCount EllipticChain FivePoints Towers; do
  out=$(lake build "LeanCore.$m" 2>&1); code=$?
  w=$(print -r -- "$out" | grep -c '^warning')
  if (( code == 0 )); then print "passed  $m  (warnings: $w)"; else print "FAILED  $m"; print -r -- "$out"; fail=1; fi
done
lake build LeanCore > /dev/null 2>&1 && print "passed  LeanCore (all files together)" || { print "FAILED  LeanCore"; fail=1; }
grep -nwE 'sorry|admit|native_decide|axiom' LeanCore/*.lean LeanCore.lean && { print "found one of the forbidden words"; fail=1; }
lake env lean CheckAxioms.lean 2>&1 | awk '/depends on axioms: \[((propext|Classical.choice|Quot.sound)(, )?)+\]$/{n++; next} /does not depend on any axioms/{n++; next} {print; b=1} END{print n" theorems use only the standard axioms"; exit b}' || fail=1
for t in tests/*.lean; do
  if out=$(lake env lean $t 2>&1) && ! print -r -- "$out" | grep -qE 'error|sorry'; then print "passed  $t"
  else print "FAILED  $t"; print -r -- "$out"; fail=1; fi
done
exit $fail
