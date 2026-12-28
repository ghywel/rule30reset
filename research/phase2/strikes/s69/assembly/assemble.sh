#!/bin/zsh
# claudeM5 (S69 and S70 assembly, after S68's): lay out a packet before the notebook is built.
# usage: assemble.sh 69|70 CHECKS OUT_ROOT NAME
#   CHECKS    the directory where tools/checks.py ran on the portal source Rule30Submission.lean
#   OUT_ROOT  an existing directory; the packet goes to OUT_ROOT/NAME, which must not exist
# Then: wolframscript -file tools/portal/build_notebook.wl OUT_ROOT/NAME/packet KIT_PIN, where KIT_PIN is a
# kit at 5fb5915 with Rule30PrizeKit and the modules in portal/imports.txt built. Last: claudeM5_seal.py OUT_ROOT/NAME 5fb5915...
set -e
N=$1; C=${2:A}; P=${3:A}/$4; HERE=${0:A:h}; A=${HERE:h:h}/s$N/assembly; R=${HERE:h:h:h:h:h}
[ ! -e $P ] || { echo "$P exists"; exit 1; }
# the portal source is kept in the packet only; its digest is in portal/source.sha256
(cd $C && shasum -a 256 -c $A/portal/source.sha256)
mkdir -p $P/packet/receipts $P/kit $P/build
cp $C/Rule30Submission.lean $A/text/{title,authors,agent,abstract,headlines}.txt $P/packet/
cp $C/check-pin.json $P/packet/receipts/; cp $A/portal/checks.txt $A/portal/fidelity.txt $P/packet/receipts/
for s in 8192 6144 4096; do cp $C/deep-$s.log $P/packet/receipts/deep-scan-$s.txt; done
cp $R/tools/portal/post.sh $R/tools/portal/post.wl $P/packet/
python3 -I $R/research/phase2/revisions/claudeM5_fill_essay.py $A/text/essay-draft.md $P/packet
cp $A/kit/*(.) $A/num.py $A/num.txt $P/kit/
cp $HERE/assemble.sh $HERE/tools/* $A/text/essay-draft.md $A/portal/{imports.txt,heads_portal.txt,reach_all.txt,source.sha256} \
   $R/research/phase2/tensor/s57/assembly/fid_compare.py \
   $R/research/phase2/revisions/claudeM5_fill_essay.py $R/research/phase2/revisions/claudeM5_seal.py $P/build/
echo "assembled $P"
