import GrammarReceiptTape
import GrammarTapeNext
import GrammarTapeAlias
import GrammarTapeAnchor
import L4YAML.Proofs.Serialization.TraceOf.LeafBridge
import L4YAML.Proofs.Scanner.AnchorReplay
open L4YAML L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Tests.Guards.GrammarReceiptTape (SafeEnd safeSep safeComments safeInline safeIndent safeOptSep safeOptInline safeDash safeQuestion safeColon safeComma safeSeqClose safeMapClose safeBlockLiteral' safeBlockFolded safeBlockNode safeBlockIndented safeBlockMapEntry safeBlockSeqEntries safeBlockMapEntries safeCompactSeq safeCompactMap safeTag safeSingle)
namespace L4YAML.Tests.Guards.GrammarSemanticTape

/-- Exact source lexical fragments with their original serialization events.
The event list is an index, not a second interpretation of the input. -/
inductive Neutral : SurfPos → SurfPos → List Event → Prop where
  | sep {n c s m} : SSeparate n c s m → Neutral s m []
  | inlineSep {s m} : SSeparateInLine s m → Neutral s m []
  | indent {n s m} : SIndent n s m → Neutral s m []
  | comments {s m} : SSLComments s m → Neutral s m []
  | lineComment {s m} : SLComment s m → Neutral s m []
  | docPrefix {s m} : SLDocumentPrefix s m → Neutral s m []
  | directive {s m ev} : TLDirective s m ev → Neutral s m ev
  | docStart {s m} : SCDirectivesEnd s m → Neutral s m [.beginDocument]
  | docStartSilent {s m} : SCDirectivesEnd s m → Neutral s m []
  | begin {s} : Neutral s s [.beginDocument]
  | docEnd {s m} : SCDocumentEnd s m → Neutral s m [.endDocument]
  | emptyNode {s m} : SENode s m → Neutral s m []
  | plain {n c s m} : SNsPlain n c s m → Neutral s m []
  | quotedSingle {n c s m} : SCSingleQuoted n c s m → NotQuote m → Neutral s m []
  | quotedDouble {n c s m} : SCDoubleQuoted n c s m → Neutral s m []
  | literal {n s m} : SCLLiteral n s m → BlockScalarEnd (SCLLiteral n) n s m → Neutral s m []
  | folded {n s m} : SCLFolded n s m → BlockScalarEnd (SCLFolded n) n s m → Neutral s m []
  | tag {s m} : SCNsTagProperty s m → TagStop m → Neutral s m (tagEvents (span s m))
  | anchor {s m} : SCNsAnchorProperty s m → Neutral s m (anchorEvents (span s m))
  | alias {s m} : SCNsAliasNode s m → Neutral s m (aliasEvents (span s m))
  | dash {s m} : GLit '-' s m → Neutral s m []
  | question {s m} : GLit '?' s m → Neutral s m []
  | colon {s m} : GLit ':' s m → Neutral s m []
  | comma {s m} : GLit ',' s m → Neutral s m []

inductive Tape : SurfPos → SurfPos → List Bool → List Bool → List Event → Prop where
  | nil {s stack} : Tape s s stack stack []
  | atom {s m stack ev} : Neutral s m ev → Tape s m stack stack ev
  | seqOpen {s m stack} : GLit '[' s m → Tape s m stack (true::stack) []
  | seqClose {s m stack} : GLit ']' s m → Tape s m (true::stack) stack []
  | mapOpen {s m stack} : GLit '{' s m → Tape s m stack (false::stack) []
  | mapClose {s m stack} : GLit '}' s m → Tape s m (false::stack) stack []
  | append {s m f a b c ev1 ev2} : Tape s m a b ev1 → Tape m f b c ev2 → Tape s f a c (ev1++ev2)

abbrev Balanced (s m : SurfPos) (ev : List Event) := ∀ stack, Tape s m stack stack ev

lemma one {s m ev} (h : Neutral s m ev) : Balanced s m ev := fun _ => .atom h
lemma join {s m f ev1 ev2} (a : Balanced s m ev1) (b : Balanced m f ev2) :
    Balanced s f (ev1++ev2) := fun stack => .append (a stack) (b stack)
lemma surroundSeq {s a b f ev} (l : GLit '[' s a) (h : Balanced a b ev) (r : GLit ']' b f) :
    Balanced s f ev := fun stack => by
  simpa using Tape.append (.seqOpen (stack:=stack) l) (Tape.append (h (true::stack)) (.seqClose r))
lemma surroundMap {s a b f ev} (l : GLit '{' s a) (h : Balanced a b ev) (r : GLit '}' b f) :
    Balanced s f ev := fun stack => by
  simpa using Tape.append (.mapOpen (stack:=stack) l) (Tape.append (h (false::stack)) (.mapClose r))

lemma opt {P : SurfPos → SurfPos → Prop} (liftP : ∀ {s m}, P s m → Balanced s m [])
    {s m} (h : GOpt P s m) : Balanced s m [] := by
  cases h with
  | none => exact fun _ => .nil
  | some _ h => exact liftP h

lemma tag {q r ev} (h : TCNsTagProperty q r ev) (ht : TagStop r) : Balanced q r ev := by
  rw [h.2]; exact one (.tag h.1 ht)
lemma anch {q r ev} (h : TCNsAnchorProperty q r ev) : Balanced q r ev := by
  rw [h.2]; exact one (.anchor h.1)
lemma alia {q r ev} (h : TCNsAliasNode q r ev) : Balanced q r ev := by
  rw [h.2]; exact one (.alias h.1)
macro "semantic_boundary" : tactic => `(tactic|
  first
    | assumption
    | exact safeSep (by assumption)
    | exact safeComments (by assumption)
    | exact safeInline (by assumption)
    | exact safeDash (by assumption)
    | exact safeQuestion (by assumption)
    | exact safeColon (by assumption)
    | exact safeComma (by assumption)
    | exact safeSeqClose (by assumption)
    | exact safeMapClose (by assumption)
    | exact safeBlockLiteral' (by assumption)
    | exact safeBlockFolded (by assumption)
    | exact safeBlockNode (by assumption)
    | exact safeBlockIndented (by assumption)
    | exact safeBlockMapEntry (by assumption)
    | exact safeBlockSeqEntries (by assumption)
    | exact safeBlockMapEntries (by assumption)
    | exact safeCompactSeq (by assumption)
    | exact safeCompactMap (by assumption)
    | solve_by_elim (maxDepth := 4) [safeOptSep,safeOptInline,safeIndent,safeDash,safeQuestion,safeColon,safeComma,safeSeqClose,safeMapClose,safeComments,safeSep,safeBlockLiteral',safeBlockFolded,safeBlockNode,safeBlockIndented,safeBlockMapEntry,safeBlockSeqEntries,safeBlockMapEntries,safeCompactSeq,safeCompactMap])

lemma props {n c s m ev} (h : TCNsProperties n c s m ev) (hm : SafeEnd m) : Balanced s m ev := by
  cases h with
  | tagFirst _ _ _ _ _ h1 h2 =>
    cases h2 with
    | none => simpa using tag h1 (safeTag h1.1 hm)
    | some _ _ _ hu =>
      cases hu with
      | mk _ _ _ _ _ hs ha =>
        simpa [List.append_assoc,hs.2] using join (tag h1 (safeTag h1.1 (safeSep hs.1)))
          (join (one (.sep hs.1)) (anch ha))
  | anchorFirst _ _ _ _ _ h1 h2 =>
    cases h2 with
    | none => simpa using anch h1
    | some _ _ _ hu =>
      cases hu with
      | mk _ _ _ _ _ hs ht =>
        simpa [List.append_assoc,hs.2] using join (anch h1)
          (join (one (.sep hs.1)) (tag ht (safeTag ht.1 hm)))

lemma sepProps {n c s m ev} (h : TOpt (TSeq (Lift (SSeparate n c)) (TCNsProperties n c)) s m ev)
    (hm : SafeEnd m) : Balanced s m ev := by
  cases h with
  | none => exact fun _ => .nil
  | some _ _ _ hu => cases hu with
    | mk _ _ _ _ _ hs hp => simpa [List.append_assoc,hs.2] using join (one (.sep hs.1)) (props hp hm)
lemma propsSep {n c s m ev} (h : TOpt (TSeq (TCNsProperties n c) (Lift (SSeparate n c))) s m ev) : Balanced s m ev := by
  cases h with
  | none => exact fun _ => .nil
  | some _ _ _ hu => cases hu with
    | mk _ _ _ _ _ hp hs => simpa [List.append_assoc,hs.2] using join (props hp (safeSep hs.1)) (one (.sep hs.1))

mutual
lemma tBlockNodeTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TBlockNode n c s m ev → SafeEnd m → Balanced s m ev
  | .blockLiteral _ _ _ _ _ _ _ h0 h1 _ h3 h4, hm => by simpa [List.append_assoc] using join (one (.sep h0)) (join (propsSep h1) (one (.literal h3 h4)))
  | .blockFolded _ _ _ _ _ _ _ h0 h1 _ h3 h4, hm => by simpa [List.append_assoc] using join (one (.sep h0)) (join (propsSep h1) (one (.folded h3 h4)))
  | .blockSeq _ _ _ _ _ _ _ _ _ h0 h1 h2, hm => by simpa [List.append_assoc] using join (sepProps h0 (by semantic_boundary)) (join (one (.comments h1)) (tBlockSeqEntriesTape h2 (by semantic_boundary)))
  | .blockMap _ _ _ _ _ _ _ _ _ h0 h1 h2, hm => by simpa [List.append_assoc] using join (sepProps h0 (by semantic_boundary)) (join (one (.comments h1)) (tBlockMapEntriesTape h2 (by semantic_boundary)))
  | .flowInBlock _ _ _ _ _ _ _ h0 _ h2 h3, hm => by simpa [List.append_assoc] using join (one (.sep h0)) (join (tFlowNodeTape h2 (by semantic_boundary)) (one (.comments h3)))
  | .emptyNode _ _ _ _ h0, hm => by simpa [List.append_assoc] using one (.comments h0)
lemma tBlockIndentedTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TBlockIndented n c s m ev → SafeEnd m → Balanced s m ev
  | .compactSeq _ _ _ _ _ _ _ h0 h1, hm => by simpa [List.append_assoc] using join (one (.indent h0)) (tCompactSeqTape h1 (by semantic_boundary))
  | .compactMap _ _ _ _ _ _ _ h0 h1, hm => by simpa [List.append_assoc] using join (one (.indent h0)) (tCompactMapTape h1 (by semantic_boundary))
  | .node _ _ _ _ _ h0, hm => by simpa [List.append_assoc] using tBlockNodeTape h0 (by semantic_boundary)
  | .empty _ _ _ _ h0, hm => by simpa [List.append_assoc] using one (.comments h0)
lemma tBlockSeqEntriesTape {n : Nat} {s m : SurfPos} {ev : List Event} : TBlockSeqEntries n s m ev → SafeEnd m → Balanced s m ev
  | .single _ _ _ _ _ _ _ h0 h1 _ h3, hm => by simpa [List.append_assoc] using join (one (.indent h0)) (join (one (.dash h1)) (tBlockIndentedTape h3 (by semantic_boundary)))
  | .cons _ _ _ _ _ _ _ _ h0 h1 _ h3 h4, hm => by simpa [List.append_assoc] using join (one (.indent h0)) (join (one (.dash h1)) (join (tBlockIndentedTape h3 (by semantic_boundary)) (tBlockSeqEntriesTape h4 (by semantic_boundary))))
lemma tBlockMapEntryTape {n : Nat} {s m : SurfPos} {ev : List Event} : TBlockMapEntry n s m ev → SafeEnd m → Balanced s m ev
  | .explicit _ _ _ _ _ _ _ _ _ h0 _ h2 h3 h4 _ h6, hm => by simpa [List.append_assoc] using join (one (.question h0)) (join (tBlockIndentedTape h2 (by semantic_boundary)) (join (one (.indent h3)) (join (one (.colon h4)) (tBlockIndentedTape h6 (by semantic_boundary)))))
  | .explicitEmpty _ _ _ _ _ h0 _ h2, hm => by simpa [List.append_assoc] using join (one (.question h0)) (tBlockIndentedTape h2 (by semantic_boundary))
  | .implicitKeyNode _ _ _ _ _ _ _ h0 h1 h2, hm => by simpa [List.append_assoc] using join (tImplicitKeyTape h0 (by semantic_boundary)) (join (one (.colon h1)) (tBlockNodeTape h2 (by semantic_boundary)))
  | .implicitKeyEmpty _ _ _ _ _ _ h0 h1 h2, hm => by simpa [List.append_assoc] using join (tImplicitKeyTape h0 (by semantic_boundary)) (join (one (.colon h1)) (one (.comments h2)))
  | .emptyKeyNode _ _ _ _ _ h0 h1, hm => by simpa [List.append_assoc] using join (one (.colon h0)) (tBlockNodeTape h1 (by semantic_boundary))
  | .emptyKeyEmpty _ _ _ _ h0 h1, hm => by simpa [List.append_assoc] using join (one (.colon h0)) (one (.comments h1))
lemma tBlockMapEntriesTape {n : Nat} {s m : SurfPos} {ev : List Event} : TBlockMapEntries n s m ev → SafeEnd m → Balanced s m ev
  | .single _ _ _ _ _ h0 h1, hm => by simpa [List.append_assoc] using join (one (.indent h0)) (tBlockMapEntryTape h1 (by semantic_boundary))
  | .cons _ _ _ _ _ _ _ h0 h1 _ h3, hm => by simpa [List.append_assoc] using join (one (.indent h0)) (join (tBlockMapEntryTape h1 (by semantic_boundary)) (tBlockMapEntriesTape h3 (by semantic_boundary)))
lemma tCompactSeqTape {n : Nat} {s m : SurfPos} {ev : List Event} : TCompactSeq n s m ev → SafeEnd m → Balanced s m ev
  | .mk _ _ _ _ _ _ _ h0 _ h2 h3, hm => by simpa [List.append_assoc] using join (one (.dash h0)) (join (tBlockIndentedTape h2 (by semantic_boundary)) (tCompactSeqTailTape h3 (by semantic_boundary)))
lemma tCompactSeqTailTape {n : Nat} {s m : SurfPos} {ev : List Event} : TCompactSeqTail n s m ev → SafeEnd m → Balanced s m ev
  | .nil _ _, hm => (fun _ => .nil)
  | .cons _ _ _ _ _ _ _ _ h0 h1 _ h3 h4, hm => by simpa [List.append_assoc] using join (one (.indent h0)) (join (one (.dash h1)) (join (tBlockIndentedTape h3 (by semantic_boundary)) (tCompactSeqTailTape h4 (by semantic_boundary))))
lemma tCompactMapTape {n : Nat} {s m : SurfPos} {ev : List Event} : TCompactMap n s m ev → SafeEnd m → Balanced s m ev
  | .mk _ _ _ _ _ _ h0 h1, hm => by simpa [List.append_assoc] using join (tBlockMapEntryTape h0 (by semantic_boundary)) (tCompactMapTailTape h1 (by semantic_boundary))
lemma tCompactMapTailTape {n : Nat} {s m : SurfPos} {ev : List Event} : TCompactMapTail n s m ev → SafeEnd m → Balanced s m ev
  | .nil _ _, hm => (fun _ => .nil)
  | .cons _ _ _ _ _ _ _ h0 _ h2 h3, hm => by simpa [List.append_assoc] using join (one (.indent h0)) (join (tBlockMapEntryTape h2 (by semantic_boundary)) (tCompactMapTailTape h3 (by semantic_boundary)))
lemma tImplicitKeyTape {s m : SurfPos} {ev : List Event} : TImplicitKey s m ev → SafeEnd m → Balanced s m ev
  | .jsonKey _ _ _ _ h0 h1 _, hm => by simpa [List.append_assoc] using join (tFlowNodeTape h0 (by semantic_boundary)) (opt (fun h => one (.inlineSep h)) h1)
  | .yamlKey _ _ _ h0 h1 _, hm => by simpa [List.append_assoc] using join (one (.plain h0)) (opt (fun h => one (.inlineSep h)) h1)
lemma tFlowNodeTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowNode n c s m ev → SafeEnd m → Balanced s m ev
  | .alias _ _ _ _ _ h0, hm => by simpa [List.append_assoc] using alia h0
  | .content _ _ _ _ _ h0, hm => by simpa [List.append_assoc] using tFlowContentTape h0 (by semantic_boundary)
  | .propsContent _ _ _ _ _ _ _ _ h0 h1 _ h3, hm => by simpa [List.append_assoc] using join (props h0 (by semantic_boundary)) (join (one (.sep h1)) (tFlowContentTape h3 (by semantic_boundary)))
  | .propsEmpty _ _ _ _ _ h0, hm => by simpa [List.append_assoc] using props h0 (by semantic_boundary)
lemma tFlowContentTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowContent n c s m ev → SafeEnd m → Balanced s m ev
  | .plain _ _ _ _ h0, hm => by simpa [List.append_assoc] using one (.plain h0)
  | .flowSeq _ _ _ _ _ h0, hm => by simpa [List.append_assoc] using tFlowSequenceTape h0 (by semantic_boundary)
  | .flowMap _ _ _ _ _ h0, hm => by simpa [List.append_assoc] using tFlowMappingTape h0 (by semantic_boundary)
  | .singleQ _ _ _ _ h0, hm => by simpa [List.append_assoc] using one (.quotedSingle h0 (safeSingle h0 (by semantic_boundary)))
  | .doubleQ _ _ _ _ h0, hm => by simpa [List.append_assoc] using one (.quotedDouble h0)
lemma tCFlowJsonContentTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TCFlowJsonContent n c s m ev → SafeEnd m → Balanced s m ev
  | .flowSeq _ _ _ _ _ h0, hm => by simpa [List.append_assoc] using tFlowSequenceTape h0 (by semantic_boundary)
  | .flowMap _ _ _ _ _ h0, hm => by simpa [List.append_assoc] using tFlowMappingTape h0 (by semantic_boundary)
  | .singleQ _ _ _ _ h0, hm => by simpa [List.append_assoc] using one (.quotedSingle h0 (safeSingle h0 (by semantic_boundary)))
  | .doubleQ _ _ _ _ h0, hm => by simpa [List.append_assoc] using one (.quotedDouble h0)
lemma tCFlowJsonNodeTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TCFlowJsonNode n c s m ev → SafeEnd m → Balanced s m ev
  | .content _ _ _ _ _ h0, hm => by simpa [List.append_assoc] using tCFlowJsonContentTape h0 (by semantic_boundary)
  | .propsContent _ _ _ _ _ _ _ _ h0 h1 h2, hm => by simpa [List.append_assoc] using join (props h0 (by semantic_boundary)) (join (one (.sep h1)) (tCFlowJsonContentTape h2 (by semantic_boundary)))
lemma tFlowSequenceTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowSequence n c s m ev → SafeEnd m → Balanced s m ev
  | .empty _ _ _ _ _ _ h0 h1 h2, hm => by simpa [List.append_assoc] using surroundSeq h0 (opt (fun h => one (.sep h)) h1) h2
  | .nonempty _ _ _ _ _ _ _ _ h0 h1 h2 h3, hm => by simpa [List.append_assoc] using surroundSeq h0 (join (opt (fun h => one (.sep h)) h1) (tFlowSeqEntriesTape h2 (by semantic_boundary))) h3
lemma tFlowSeqEntriesTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowSeqEntries n c s m ev → SafeEnd m → Balanced s m ev
  | .single _ _ _ _ _ _ h0 h1, hm => by simpa [List.append_assoc] using join (tFlowSeqEntryTape h0 (by semantic_boundary)) (opt (fun h => one (.sep h)) h1)
  | .consMore _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm => by simpa [List.append_assoc] using join (tFlowSeqEntryTape h0 (safeOptSep h1 (safeComma h2))) (join (opt (fun h => one (.sep h)) h1) (join (one (.comma h2)) (join (opt (fun h => one (.sep h)) h3) (tFlowSeqEntriesTape h4 (by semantic_boundary)))))
  | .consEnd _ _ _ _ _ _ _ _ h0 h1 h2 h3, hm => by simpa [List.append_assoc] using join (tFlowSeqEntryTape h0 (safeOptSep h1 (safeComma h2))) (join (opt (fun h => one (.sep h)) h1) (join (one (.comma h2)) (opt (fun h => one (.sep h)) h3)))
lemma tFlowSeqEntryTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowSeqEntry n c s m ev → SafeEnd m → Balanced s m ev
  | .node _ _ _ _ _ h0, hm => by simpa [List.append_assoc] using tFlowNodeTape h0 (by semantic_boundary)
  | .pairValue _ _ _ _ _ _ _ _ _ _ h0 h1 _ _ h3 h4 h5, hm => by simpa [List.append_assoc] using join (tFlowNodeTape h0 (safeOptSep h1 (safeColon h3))) (join (opt (fun h => one (.sep h)) h1) (join (one (.colon h3)) (join (one (.sep h4)) (tFlowNodeTape h5 (by semantic_boundary)))))
  | .pairEmpty _ _ _ _ _ _ _ h0 h1 _ _ h3, hm => by simpa [List.append_assoc] using join (tFlowNodeTape h0 (safeOptSep h1 (safeColon h3))) (join (opt (fun h => one (.sep h)) h1) (one (.colon h3)))
  | .pairJsonAdjacentValue _ _ _ _ _ _ _ _ _ _ h0 h1 _ _ h3 h4 h5, hm => by simpa [List.append_assoc] using join (tCFlowJsonNodeTape h0 (safeOptSep h1 (safeColon h3))) (join (opt (fun h => one (.sep h)) h1) (join (one (.colon h3)) (join (opt (fun h => one (.sep h)) h4) (tFlowNodeTape h5 (by semantic_boundary)))))
  | .explicitPairJsonAdjacentValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6, hm => by simpa [List.append_assoc] using join (one (.question h0)) (join (one (.sep h1)) (join (tCFlowJsonNodeTape h2 (safeOptSep h3 (safeColon h4))) (join (opt (fun h => one (.sep h)) h3) (join (one (.colon h4)) (join (opt (fun h => one (.sep h)) h5) (tFlowNodeTape h6 (by semantic_boundary)))))))
  | .explicitPairValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6, hm => by simpa [List.append_assoc] using join (one (.question h0)) (join (one (.sep h1)) (join (tFlowNodeTape h2 (safeOptSep h3 (safeColon h4))) (join (opt (fun h => one (.sep h)) h3) (join (one (.colon h4)) (join (one (.sep h5)) (tFlowNodeTape h6 (by semantic_boundary)))))))
  | .explicitPairEmpty _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm => by simpa [List.append_assoc] using join (one (.question h0)) (join (one (.sep h1)) (join (tFlowNodeTape h2 (safeOptSep h3 (safeColon h4))) (join (opt (fun h => one (.sep h)) h3) (one (.colon h4)))))
  | .explicitPairKeyOnly _ _ _ _ _ _ _ h0 h1 h2, hm => by simpa [List.append_assoc] using join (one (.question h0)) (join (one (.sep h1)) (tFlowNodeTape h2 (by semantic_boundary)))
  | .explicitPairEmptyNodes _ _ _ _ _ h0 h1, hm => by simpa [List.append_assoc] using join (one (.question h0)) (one (.sep h1))
  | .emptyKeyValue _ _ _ _ _ _ _ h0 h1 h2, hm => by simpa [List.append_assoc] using join (one (.colon h0)) (join (one (.sep h1)) (tFlowNodeTape h2 (by semantic_boundary)))
  | .emptyKeyEmpty _ _ _ _ h0, hm => by simpa [List.append_assoc] using one (.colon h0)
  | .explicitEmptyKeyValue _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm => by simpa [List.append_assoc] using join (one (.question h0)) (join (one (.sep h1)) (join (one (.colon h2)) (join (one (.sep h3)) (tFlowNodeTape h4 (by semantic_boundary)))))
  | .explicitEmptyKeyEmpty _ _ _ _ _ _ h0 h1 h2, hm => by simpa [List.append_assoc] using join (one (.question h0)) (join (one (.sep h1)) (one (.colon h2)))
lemma tFlowMappingTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowMapping n c s m ev → SafeEnd m → Balanced s m ev
  | .empty _ _ _ _ _ _ h0 h1 h2, hm => by simpa [List.append_assoc] using surroundMap h0 (opt (fun h => one (.sep h)) h1) h2
  | .nonempty _ _ _ _ _ _ _ _ h0 h1 h2 h3, hm => by simpa [List.append_assoc] using surroundMap h0 (join (opt (fun h => one (.sep h)) h1) (tFlowMapEntriesTape h2 (by semantic_boundary))) h3
lemma tFlowMapEntriesTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowMapEntries n c s m ev → SafeEnd m → Balanced s m ev
  | .single _ _ _ _ _ _ h0 h1, hm => by simpa [List.append_assoc] using join (tFlowMapEntryTape h0 (by semantic_boundary)) (opt (fun h => one (.sep h)) h1)
  | .consMore _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm => by simpa [List.append_assoc] using join (tFlowMapEntryTape h0 (safeOptSep h1 (safeComma h2))) (join (opt (fun h => one (.sep h)) h1) (join (one (.comma h2)) (join (opt (fun h => one (.sep h)) h3) (tFlowMapEntriesTape h4 (by semantic_boundary)))))
  | .consEnd _ _ _ _ _ _ _ _ h0 h1 h2 h3, hm => by simpa [List.append_assoc] using join (tFlowMapEntryTape h0 (safeOptSep h1 (safeComma h2))) (join (opt (fun h => one (.sep h)) h1) (join (one (.comma h2)) (opt (fun h => one (.sep h)) h3)))
lemma tFlowMapEntryTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowMapEntry n c s m ev → SafeEnd m → Balanced s m ev
  | .explicitValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6, hm => by simpa [List.append_assoc] using join (one (.question h0)) (join (one (.sep h1)) (join (tFlowNodeTape h2 (safeOptSep h3 (safeColon h4))) (join (opt (fun h => one (.sep h)) h3) (join (one (.colon h4)) (join (one (.sep h5)) (tFlowNodeTape h6 (by semantic_boundary)))))))
  | .explicitEmpty _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm => by simpa [List.append_assoc] using join (one (.question h0)) (join (one (.sep h1)) (join (tFlowNodeTape h2 (safeOptSep h3 (safeColon h4))) (join (opt (fun h => one (.sep h)) h3) (one (.colon h4)))))
  | .explicitKeyOnly _ _ _ _ _ _ _ h0 h1 h2, hm => by simpa [List.append_assoc] using join (one (.question h0)) (join (one (.sep h1)) (tFlowNodeTape h2 (by semantic_boundary)))
  | .implicitValue _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm => by simpa [List.append_assoc] using join (tFlowNodeTape h0 (safeOptSep h1 (safeColon h2))) (join (opt (fun h => one (.sep h)) h1) (join (one (.colon h2)) (join (one (.sep h3)) (tFlowNodeTape h4 (by semantic_boundary)))))
  | .implicitEmpty _ _ _ _ _ _ _ h0 h1 h2, hm => by simpa [List.append_assoc] using join (tFlowNodeTape h0 (safeOptSep h1 (safeColon h2))) (join (opt (fun h => one (.sep h)) h1) (one (.colon h2)))
  | .jsonKeyAdjacentValue _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm => by simpa [List.append_assoc] using join (tCFlowJsonNodeTape h0 (safeOptSep h1 (safeColon h2))) (join (opt (fun h => one (.sep h)) h1) (join (one (.colon h2)) (join (opt (fun h => one (.sep h)) h3) (tFlowNodeTape h4 (by semantic_boundary)))))
  | .explicitJsonKeyAdjacentValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6, hm => by simpa [List.append_assoc] using join (one (.question h0)) (join (one (.sep h1)) (join (tCFlowJsonNodeTape h2 (safeOptSep h3 (safeColon h4))) (join (opt (fun h => one (.sep h)) h3) (join (one (.colon h4)) (join (opt (fun h => one (.sep h)) h5) (tFlowNodeTape h6 (by semantic_boundary)))))))
  | .bareKey _ _ _ _ _ h0, hm => by simpa [List.append_assoc] using tFlowNodeTape h0 (by semantic_boundary)
  | .emptyKeyValue _ _ _ _ _ _ _ h0 h1 h2, hm => by simpa [List.append_assoc] using join (one (.colon h0)) (join (one (.sep h1)) (tFlowNodeTape h2 (by semantic_boundary)))
  | .emptyKeyEmpty _ _ _ _ h0, hm => by simpa [List.append_assoc] using one (.colon h0)
  | .explicitEmptyNodes _ _ _ _ _ h0 h1, hm => by simpa [List.append_assoc] using join (one (.question h0)) (one (.sep h1))
  | .explicitEmptyKeyValue _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm => by simpa [List.append_assoc] using join (one (.question h0)) (join (one (.sep h1)) (join (one (.colon h2)) (join (one (.sep h3)) (tFlowNodeTape h4 (by semantic_boundary)))))
  | .explicitEmptyKeyEmpty _ _ _ _ _ _ h0 h1 h2, hm => by simpa [List.append_assoc] using join (one (.question h0)) (join (one (.sep h1)) (one (.colon h2)))
end
/-- Every original bare document has a tape with precisely the events of
that same derivation, including the exact spelling and extent of every
anchor and alias and the order in which they appear. -/
theorem original_body_events {q r : SurfPos} {ev : List Event}
    (h : TLBareDocument q r ev) : Balanced q r ev := by
  cases h with
  | mk _ _ _ hn _ => exact tBlockNodeTape hn (safeBlockNode hn)


lemma gstar {P : SurfPos → SurfPos → Prop} (lp : ∀ {s m}, P s m → Balanced s m [])
    {s m} (h : GStar P s m) : Balanced s m [] := by
  induction h with
  | nil => exact fun _ => .nil
  | cons _ _ _ h1 _ ih => exact join (lp h1) ih

lemma tstar {P : TRel} (lp : ∀ {s m ev}, P s m ev → Balanced s m ev)
    {s m ev} (h : TStar P s m ev) : Balanced s m ev := by
  induction h with
  | nil => exact fun _ => .nil
  | cons _ _ _ _ _ h1 _ ih => exact join (lp h1) ih

lemma tplus {P : TRel} (lp : ∀ {s m ev}, P s m ev → Balanced s m ev)
    {s m ev} (h : TPlus P s m ev) : Balanced s m ev := by
  cases h with
  | mk _ _ _ _ _ h1 h2 => exact join (lp h1) (tstar lp h2)

lemma topt {P : TRel} (lp : ∀ {s m ev}, P s m ev → Balanced s m ev)
    {s m ev} (h : TOpt P s m ev) : Balanced s m ev := by
  cases h with
  | none => exact fun _ => .nil
  | some _ _ _ h => exact lp h

lemma directiveRun {s m ev} (h : TLDirectiveRun s m ev) : Balanced s m ev := by
  cases h with
  | plain _ _ _ hp => exact tplus (fun h => one (.directive h.1)) hp
  | yaml _ _ _ _ _ _ _ h1 h2 h3 =>
    simpa [List.append_assoc] using (join (tstar (fun h => one (.directive h.1)) h1)
        (join (one (.directive h2.1)) (tstar (fun h => one (.directive h.1)) h3)))

lemma explicitBody {s m ev} (h : TLExplicitBody s m ev) : Balanced s m ev := by
  cases h with
  | left _ _ _ hb => exact original_body_events hb
  | right _ _ _ he =>
    cases he with
    | mk _ _ _ _ _ h1 h2 =>
      simpa [h1.2,h2.2] using join (one (.emptyNode h1.1)) (one (.comments h2.1))

lemma explicitDoc {s m ev} (h : TLExplicitDocument s m ev) : Balanced s m ev := by
  cases h with
  | withContent _ _ _ _ hd hb => exact join (one (.docStart hd)) (explicitBody hb)

/-- The begin-document event precedes declarations, precisely as in the
original grammar. The later concrete marker is silent in this one arm. -/
lemma directiveDoc {s m ev} (h : TLDirectiveDocument s m ev) : Balanced s m ev := by
  cases h with
  | mk _ _ _ _ _ _ hr hd hb =>
    simpa [List.append_assoc] using join (one (.begin (s:=_)))
      (join (directiveRun hr) (join (one (.docStartSilent hd)) (explicitBody hb)))

lemma anyDoc {s m ev} (h : TLAnyDocument s m ev) : Balanced s m ev := by
  cases h with
  | directive _ _ _ hd => exact directiveDoc hd
  | explicit _ _ _ he => exact explicitDoc he
  | bare _ _ _ hb => exact original_body_events hb

lemma suffixDoc {s m ev} (h : TLDocumentSuffix s m ev) : Balanced s m ev := by
  cases h with
  | mk _ _ _ hd hc => exact join (one (.docEnd hd)) (one (.comments hc))

lemma stream {s m ev} (h : TLYamlStream s m ev) : Balanced s m ev := by
  induction h with
  | single _ _ _ _ _ _ hp hd hs =>
    simpa [List.append_assoc] using join (one (.docPrefix hp)) (join (topt anyDoc hd) (tstar suffixDoc hs))
  | suffixContinue _ _ _ _ _ _ _ _ _ _ _ hs hc hd ht ih =>
    simpa [List.append_assoc] using join ih (join (tplus suffixDoc hs) (join (gstar (fun h => one (.lineComment h)) hc)
      (join (topt anyDoc hd) (tstar suffixDoc ht))))
  | implicitContinue _ _ _ _ _ _ _ _ _ hc hd ht ih =>
    simpa [List.append_assoc] using join ih (join (gstar (fun h => one (.lineComment h)) hc)
      (join (topt explicitDoc hd) (tstar suffixDoc ht)))

/-- Source semantic tape is precisely the original full trace, including
multiple documents, reset events, declaration ordering and all nested flows. -/
theorem original_stream_events {i : String} {ev : List Event} (h : TraceOf i ev) :
    ∃ col, Tape ⟨i.toList,0⟩ ⟨[],col⟩ [] [] ev := by
  obtain ⟨col,ht⟩ := h
  exact ⟨col,stream ht []⟩


open L4YAML.Scanner
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.Serialization
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Tests.Guards.GrammarTapeNext (neutral_next fragment_next)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.OwedSeedPrice (behindMark)

/-- The semantic journal's zero-width document reset is the only event
that can be advanced without a productive lexical scan. -/
def Virtual (ev : List Event) : Prop := ∀ e∈ev, e=.beginDocument

lemma Virtual.append {a b : List Event} (ha : Virtual a) (hb : Virtual b) : Virtual (a++b) := by
  intro e he
  rcases List.mem_append.mp he with h|h
  · exact ha _ h
  · exact hb _ h

lemma neutral_next_semantic {q r : SurfPos} {ev : List Event} (h : Neutral q r ev) :
    (skipSep q=skipSep r ∧ Virtual ev) ∨ (skipSep q=q ∧ q.chars≠[]) := by
  have liftQuiet (h' : GrammarReceiptTape.Neutral q r) (he : ev=[]) :
      (skipSep q=skipSep r ∧ Virtual ev) ∨ (skipSep q=q ∧ q.chars≠[]) := by
    rcases neutral_next h' with hh|hh
    · exact Or.inl ⟨hh,by simp [he,Virtual]⟩
    · exact Or.inr hh
  cases h with
  | sep h => exact liftQuiet (.sep h) rfl
  | inlineSep h => exact liftQuiet (.inlineSep h) rfl
  | indent h => exact liftQuiet (.indent h) rfl
  | comments h => exact liftQuiet (.comments h) rfl
  | lineComment h => exact liftQuiet (.lineComment h) rfl
  | docPrefix h => exact liftQuiet (.docPrefix h) rfl
  | emptyNode h => exact liftQuiet (.emptyNode h) rfl
  | plain h => exact liftQuiet (.plain h) rfl
  | quotedSingle h ht => exact liftQuiet (.quotedSingle h ht) rfl
  | quotedDouble h => exact liftQuiet (.quotedDouble h) rfl
  | literal h ht => exact liftQuiet (.literal h ht) rfl
  | folded h ht => exact liftQuiet (.folded h ht) rfl
  | dash h => exact liftQuiet (.dash h) rfl
  | question h => exact liftQuiet (.question h) rfl
  | colon h => exact liftQuiet (.colon h) rfl
  | comma h => exact liftQuiet (.comma h) rfl
  | directive h => cases h.1 <;> exact .inr (by simp [skipSep,skip])
  | docStart h | docStartSilent h => cases h; exact .inr (by simp [skipSep,skip])
  | docEnd h => cases h; exact .inr (by simp [skipSep,skip])
  | begin => exact .inl ⟨rfl,by simp [Virtual]⟩
  | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; exact .inr (by simp [skipSep,skip])
  | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; exact .inr (by simp [skipSep,skip])
  | alias h => obtain ⟨_,_,rfl⟩ := alias_head h; exact .inr (by simp [skipSep,skip])

inductive Fragment : SurfPos → SurfPos → List Bool → List Bool → List Event → Prop where
  | neutral {q r stack ev} : Neutral q r ev → Fragment q r stack stack ev
  | seqOpen {q r stack} : GLit '[' q r → Fragment q r stack (true::stack) []
  | seqClose {q r stack} : GLit ']' q r → Fragment q r (true::stack) stack []
  | mapOpen {q r stack} : GLit '{' q r → Fragment q r stack (false::stack) []
  | mapClose {q r stack} : GLit '}' q r → Fragment q r (false::stack) stack []

/-- Event-preserving source zipper. Whitespace is not a guessed cursor
move; each consuming fragment retains precisely its own event list. -/
theorem next {q f : SurfPos} {a b : List Bool} {ev : List Event} (h : Tape q f a b ev) :
    (a=b ∧ skipSep q=skipSep f ∧ Virtual ev) ∨
    ∃ r k before here after, ev=before++here++after ∧ Virtual before ∧
      (skipSep q).chars≠[] ∧ Fragment (skipSep q) r a k here ∧ Tape r f k b after := by
  induction h with
  | nil => exact .inl ⟨rfl,rfl,by simp [Virtual]⟩
  | @atom q r stack ev h =>
    rcases neutral_next_semantic h with ⟨hs,hv⟩|⟨hs,hn⟩
    · exact .inl ⟨rfl,hs,hv⟩
    · exact .inr ⟨_,_,[],ev,[],by simp,by simp [Virtual],by rwa [hs],by rw [hs]; exact .neutral h,.nil⟩
  | seqOpen h =>
    cases h
    exact .inr ⟨_,_,[],[],[],rfl,by simp [Virtual],by simp [skipSep,skip],.seqOpen (.mk _ _),.nil⟩
  | seqClose h =>
    cases h
    exact .inr ⟨_,_,[],[],[],rfl,by simp [Virtual],by simp [skipSep,skip],.seqClose (.mk _ _),.nil⟩
  | mapOpen h =>
    cases h
    exact .inr ⟨_,_,[],[],[],rfl,by simp [Virtual],by simp [skipSep,skip],.mapOpen (.mk _ _),.nil⟩
  | mapClose h =>
    cases h
    exact .inr ⟨_,_,[],[],[],rfl,by simp [Virtual],by simp [skipSep,skip],.mapClose (.mk _ _),.nil⟩
  | append hleft hright ih1 ih2 =>
    rcases ih1 with ⟨rfl,hs,hv⟩|⟨r,k,bef,cur,aft,he,hv,hn,hf,hr⟩
    · rcases ih2 with ⟨rfl,hs',hv'⟩|⟨r,k,bef,cur,aft,he,hv',hn,hf,hr⟩
      · exact .inl ⟨rfl,hs.trans hs',hv.append hv'⟩
      · rw [←hs] at hn hf
        exact .inr ⟨r,k,_,cur,aft,by rw [he]; simp [List.append_assoc],hv.append hv',hn,hf,hr⟩
    · exact .inr ⟨r,k,bef,cur,_,by rw [he]; simp [List.append_assoc],hv,hn,hf,.append hr hright⟩

lemma chain_events {flag : Bool} {q r : SurfPos} {ev : List Event} (h : Chain flag q r ev) :
    Balanced q r ev := by
  induction h with
  | nil => exact fun _ => .nil
  | skip _ _ _ _ _ hc _ ih => exact join (one (.lineComment hc)) ih
  | suffix _ _ _ _ _ _ hs _ ih => exact join (suffixDoc hs) ih
  | explicit _ _ _ _ _ _ hs _ ih => exact join (explicitDoc hs) ih
  | doc _ _ _ _ _ hd _ ih => exact join (anyDoc hd) ih

/-- The initial native position behind a leading mark retains exactly the
source grammar's original event list, with its independent well-formedness. -/
theorem original_member_journal {i : String} (hm : Member i) :
    ∃ col ev, Tape (behindMark i.toList) ⟨[],col⟩ [] [] ev ∧ SerializationWellFormed ev := by
  obtain ⟨ev,col,htr⟩ := hm.1
  have hw := hm.2 ev ⟨col,htr⟩
  obtain ⟨s₀,hpre,k⟩ := stream_chain htr
  have hch := k (.nil false _)
  have hmark := L4YAML.Tests.Guards.OwedSeedClosure.seed_mark _ _ _ _ hpre hch rfl
  have hbal := join (gstar (fun h => one (.lineComment h)) hmark) (chain_events hch)
  exact ⟨col,ev,by simpa using hbal [],hw⟩

/-- Event-aware alias seek: skipped source fragments cannot introduce
an alias or an anchor. The original lexical alias is retained verbatim. -/
lemma neutral_seek_alias {s m q : SurfPos} {ev : List Event} (h : Neutral s m ev)
    (hq : skipSep s=q) (hch : q.chars.head?=some '*') :
    (skipSep m=q ∧ Virtual ev) ∨
      (SCNsAliasNode q m ∧ ev=aliasEvents (span q m)) := by
  have he : (skipSep s).chars.head?=some '*' := hq ▸ hch
  cases h with
  | sep h => exact .inl ⟨(sep_skip h).symm.trans hq,by simp [Virtual]⟩
  | inlineSep h => exact .inl ⟨(sepInLine_skip h).symm.trans hq,by simp [Virtual]⟩
  | indent h => exact .inl ⟨(sindent_skip h).symm.trans hq,by simp [Virtual]⟩
  | comments h => exact .inl ⟨(sslComments_skip h).symm.trans hq,by simp [Virtual]⟩
  | lineComment h => exact .inl ⟨(slComment_skip h).symm.trans hq,by simp [Virtual]⟩
  | emptyNode h => cases h; exact .inl ⟨hq,by simp [Virtual]⟩
  | begin => exact .inl ⟨hq,by simp [Virtual]⟩
  | docPrefix h =>
    cases h with
    | comments _ _ h => exact .inl ⟨(gstar_slComment_skip h).symm.trans hq,by simp [Virtual]⟩
    | bom _ _ _ _ => simp [skipSep,skip] at he
  | plain h =>
    rw [skipSep_stop (contentHead_sepStop (plain_contentHead h))] at he
    obtain ⟨_,hf,_⟩ := plain_steps h
    cases hf with
    | nonIndicator ch rest col _ hi =>
      simp at he; subst ch; exact (hi (by decide)).elim
    | dashSafe _ _ _ _ => simp at he
    | colonSafe _ _ _ _ => simp at he
    | questionSafe _ _ _ _ => simp at he
  | directive h => cases h.1 <;> simp [skipSep,skip] at he
  | docStart h | docStartSilent h | docEnd h => cases h <;> simp [skipSep,skip] at he
  | quotedSingle h _ => cases h with | mk _ _ _ hl _ _ => cases hl; simp [skipSep,skip] at he
  | quotedDouble h => cases h with | mk _ _ _ hl _ _ => cases hl; simp [skipSep,skip] at he
  | literal h _ => cases h <;> simp [skipSep,skip] at he
  | folded h _ => cases h <;> simp [skipSep,skip] at he
  | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp [skipSep,skip] at he
  | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp [skipSep,skip] at he
  | alias h =>
    obtain ⟨rest,k,rfl⟩ := alias_head h
    have hs : skipSep ⟨'*' :: rest,k⟩=⟨'*' :: rest,k⟩ := by simp [skipSep,skip]
    rw [hs] at hq; subst q
    exact .inr ⟨h,rfl⟩
  | dash h | question h | colon h | comma h => cases h; simp [skipSep,skip] at he

/-- Event-aware anchor seek: skipped source fragments cannot introduce
an anchor or an alias. The original lexical anchor is retained verbatim. -/
lemma neutral_seek_anchor {s m q : SurfPos} {ev : List Event} (h : Neutral s m ev)
    (hq : skipSep s=q) (hch : q.chars.head?=some '&') :
    (skipSep m=q ∧ Virtual ev) ∨
      (SCNsAnchorProperty q m ∧ ev=anchorEvents (span q m)) := by
  have he : (skipSep s).chars.head?=some '&' := hq ▸ hch
  cases h with
  | sep h => exact .inl ⟨(sep_skip h).symm.trans hq,by simp [Virtual]⟩
  | inlineSep h => exact .inl ⟨(sepInLine_skip h).symm.trans hq,by simp [Virtual]⟩
  | indent h => exact .inl ⟨(sindent_skip h).symm.trans hq,by simp [Virtual]⟩
  | comments h => exact .inl ⟨(sslComments_skip h).symm.trans hq,by simp [Virtual]⟩
  | lineComment h => exact .inl ⟨(slComment_skip h).symm.trans hq,by simp [Virtual]⟩
  | emptyNode h => cases h; exact .inl ⟨hq,by simp [Virtual]⟩
  | begin => exact .inl ⟨hq,by simp [Virtual]⟩
  | docPrefix h =>
    cases h with
    | comments _ _ h => exact .inl ⟨(gstar_slComment_skip h).symm.trans hq,by simp [Virtual]⟩
    | bom _ _ _ _ => simp [skipSep,skip] at he
  | plain h =>
    rw [skipSep_stop (contentHead_sepStop (plain_contentHead h))] at he
    obtain ⟨_,hf,_⟩ := plain_steps h
    cases hf with
    | nonIndicator ch rest col _ hi =>
      simp at he; subst ch; exact (hi (by decide)).elim
    | dashSafe _ _ _ _ => simp at he
    | colonSafe _ _ _ _ => simp at he
    | questionSafe _ _ _ _ => simp at he
  | directive h => cases h.1 <;> simp [skipSep,skip] at he
  | docStart h | docStartSilent h | docEnd h => cases h <;> simp [skipSep,skip] at he
  | quotedSingle h _ => cases h with | mk _ _ _ hl _ _ => cases hl; simp [skipSep,skip] at he
  | quotedDouble h => cases h with | mk _ _ _ hl _ _ => cases hl; simp [skipSep,skip] at he
  | literal h _ => cases h <;> simp [skipSep,skip] at he
  | folded h _ => cases h <;> simp [skipSep,skip] at he
  | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp [skipSep,skip] at he
  | alias h => obtain ⟨_,_,rfl⟩ := alias_head h; simp [skipSep,skip] at he
  | anchor h =>
    obtain ⟨rest,k,rfl⟩ := anchor_head h
    have hs : skipSep ⟨'&' :: rest,k⟩=⟨'&' :: rest,k⟩ := by simp [skipSep,skip]
    rw [hs] at hq; subst q
    exact .inr ⟨h,rfl⟩
  | dash h | question h | colon h | comma h => cases h; simp [skipSep,skip] at he

theorem tape_seek_alias {s f q : SurfPos} {a b : List Bool} {ev : List Event} (h : Tape s f a b ev)
    (hq : skipSep s=q) (hch : q.chars.head?=some '*') :
    (a=b ∧ skipSep f=q ∧ Virtual ev) ∨
    ∃ r before after, ev=before++aliasEvents (span q r)++after ∧ Virtual before ∧
      SCNsAliasNode q r ∧ Tape r f a b after := by
  induction h with
  | nil => exact .inl ⟨rfl,hq,by simp [Virtual]⟩
  | atom h =>
    rcases neutral_seek_alias h hq hch with ⟨hh,hv⟩|⟨hd,he⟩
    · exact .inl ⟨rfl,hh,hv⟩
    · exact .inr ⟨_,[],[],by simpa using he,by simp [Virtual],hd,.nil⟩
  | seqOpen h | seqClose h | mapOpen h | mapClose h =>
    cases h
    simp [skipSep,skip] at hq
    subst q
    simp at hch
  | append hl hr ih1 ih2 =>
    rcases ih1 hq with ⟨rfl,hm,hv⟩|⟨r,bef,aft,he,hv,hd,ht⟩
    · rcases ih2 hm with ⟨rfl,hf,hv'⟩|⟨r,bef,aft,he,hv',hd,ht⟩
      · exact .inl ⟨rfl,hf,hv.append hv'⟩
      · exact .inr ⟨r,_,aft,by rw [he]; simp [List.append_assoc],hv.append hv',hd,ht⟩
    · exact .inr ⟨r,bef,_,by rw [he]; simp [List.append_assoc],hv,hd,.append ht hr⟩

#print axioms tape_seek_alias
theorem tape_seek_anchor {s f q : SurfPos} {a b : List Bool} {ev : List Event} (h : Tape s f a b ev)
    (hq : skipSep s=q) (hch : q.chars.head?=some '&') :
    (a=b ∧ skipSep f=q ∧ Virtual ev) ∨
    ∃ r before after, ev=before++anchorEvents (span q r)++after ∧ Virtual before ∧
      SCNsAnchorProperty q r ∧ Tape r f a b after := by
  induction h with
  | nil => exact .inl ⟨rfl,hq,by simp [Virtual]⟩
  | atom h =>
    rcases neutral_seek_anchor h hq hch with ⟨hh,hv⟩|⟨hd,he⟩
    · exact .inl ⟨rfl,hh,hv⟩
    · exact .inr ⟨_,[],[],by simpa using he,by simp [Virtual],hd,.nil⟩
  | seqOpen h | seqClose h | mapOpen h | mapClose h =>
    cases h
    simp [skipSep,skip] at hq
    subst q
    simp at hch
  | append hl hr ih1 ih2 =>
    rcases ih1 hq with ⟨rfl,hm,hv⟩|⟨r,bef,aft,he,hv,hd,ht⟩
    · rcases ih2 hm with ⟨rfl,hf,hv'⟩|⟨r,bef,aft,he,hv',hd,ht⟩
      · exact .inl ⟨rfl,hf,hv.append hv'⟩
      · exact .inr ⟨r,_,aft,by rw [he]; simp [List.append_assoc],hv.append hv',hd,ht⟩
    · exact .inr ⟨r,bef,_,by rw [he]; simp [List.append_assoc],hv,hd,.append ht hr⟩

#print axioms tape_seek_anchor
#print axioms original_member_journal
#print axioms next
#print axioms original_stream_events
#print axioms original_body_events
end L4YAML.Tests.Guards.GrammarSemanticTape
