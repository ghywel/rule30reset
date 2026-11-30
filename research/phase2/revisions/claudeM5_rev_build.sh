#!/bin/bash
# claudeM5: build one revision packet up to its notebook: assemble the portal source, compile it at the pin, run the
# pin checks, lay out PACKET/packet with the text files, fill the essay and build the notebook.
# Usage: RULE30TOOLS=DIR claudeM5_rev_build.sh WORK TEXTDIR PACKET OWN.lean [OWN.lean ...]
#   WORK holds portal/ (built here); TEXTDIR holds header.lean, essay-draft.md, title.txt, abstract.txt, headlines.txt
set -e
export PATH=$HOME/.elan/bin:$PATH
WORK=$1; TEXT=$2; PK=$3; shift 3
R=$(cd "$(dirname "$0")/../../.." && pwd); T=${RULE30TOOLS:?set RULE30TOOLS to the folder holding kit-main, kit-5fb5915 and s39}; REV=$R/research/phase2/revisions
mkdir -p $WORK/portal $PK/packet/receipts $PK/kit $PK/build
KEEP_KIT_NAMESPACES=${KEEP_KIT_NAMESPACES:-0} python3 -I $REV/claudeM5_portal_assemble.py $T/kit-main/lean $T/kit-5fb5915/lean $TEXT/header.lean $WORK/portal/Rule30Submission.lean "$@"
cp $TEXT/headlines.txt $WORK/portal/headlines.txt
s=$(date +%s); (cd $T/kit-5fb5915 && lake env bash -c "cd $WORK/portal && lean -o Rule30Submission.olean Rule30Submission.lean" </dev/null > $WORK/portal/compile.out 2>&1); echo "compile at the pin: $(( $(date +%s)-s )) s, warnings $(grep -c warning $WORK/portal/compile.out || true)"
$REV/claudeM5_pin_checks.sh $WORK/portal $T/kit-5fb5915 $R/research/phase2/borrowed/s37/claudeM5_deep_scan.lean
cp $WORK/portal/Rule30Submission.lean $TEXT/title.txt $TEXT/abstract.txt $TEXT/headlines.txt $PK/packet/
cp $T/s39/S39-packet-b/packet/agent.txt $T/s39/S39-packet-b/packet/authors.txt $PK/packet/
cp $R/tools/portal/post.sh $R/tools/portal/post.wl $PK/packet/
cp $WORK/portal/check-pin.json $PK/packet/receipts/check-pin.json
python3 -I $REV/claudeM5_fill_essay.py $TEXT/essay-draft.md $PK/packet
s=$(date +%s); (cd $R && wolframscript -file tools/portal/build_notebook.wl $PK/packet $T/kit-5fb5915 > $WORK/notebook.out 2>&1); echo "notebook exit $? in $(( $(date +%s)-s )) s"
python3 -c "import json; d=json.load(open('$PK/packet/build.json')); print({k:d.get(k) for k in ('build_seconds','kernelcheck_ok','embedded_source_matches','abstract_matches','output_cells','failed_outputs','message_cells','local_paths')})"
