#!/bin/bash
# claudeM5, S36 carrying read: stock checks of the five headline modules, a missing-headline control and leanchecker.
# Usage: claudeM5_check36.sh BUILD_DIR KIT_LEAN_DIR  (BUILD_DIR holds the S36 .olean files; KIT_LEAN_DIR is the kit's lean/)
S=$1
KIT=$2; cd "$KIT"
export PATH="$(dirname "$(command -v lake)"):$PATH"
W=Ruliology.CellularAutomata.Rule30WesternPeriodTwo; F=Ruliology.CellularAutomata.Rule30FallParities
while read -r mod rest; do
  H=""; for h in $rest; do H="$H --headline $h"; done
  lake env sh -c "LEAN_PATH=\"\$LEAN_PATH:$S\" lean --run ../Check.lean $mod --claim partial $H" 2>/dev/null > $S/check-$mod.out
  python3 - "$S/check-$mod.out" "$mod" <<'PY'
import json,sys
t=open(sys.argv[1]).read(); i=t.find('{"claim"')
if i<0: print(sys.argv[2],'no json'); sys.exit()
d=json.loads(t[i:]); json.dump(d,open(sys.argv[1][:-4]+'.json','w'))
print(sys.argv[2], d['verdict'], d['replay'], d['newAxioms'], [(h['name'].split('.')[-1], h.get('ok'), h.get('axioms')) for h in d['headlines']])
PY
done <<LIST
WesternPeriodTwo $W.no_period_two_of_western_falls $W.no_western_fall
WesternLocalization $W.western_localization_of_period_two $W.no_period_two_of_western_omissions
PhysicalParity $F.east_of_seven_one_seven $F.two_parities_every_23 $F.unique_22_calendar
PhysicalBands $F.two_sites_every_39
PrizeBand $F.period_two_requires_western_band
LIST
lake env sh -c "LEAN_PATH=\"\$LEAN_PATH:$S\" lean --run ../Check.lean WesternLocalization --claim partial --headline $W.no_such_theorem" 2>/dev/null | python3 -c "
import json,sys; t=sys.stdin.read(); d=json.loads(t[t.index('{\"claim\"'):]); print('missing-headline control:', d['verdict'])"
for m in WesternPeriodTwo PhysicalCertificateGolden WesternLocalization PhysicalParity PhysicalCertificateHoleData PhysicalBands PrizeBand; do
  lake env sh -c "LEAN_PATH=\"\$LEAN_PATH:$S\" leanchecker $m" > /dev/null 2>&1; echo "leanchecker $m exit $?"
done
