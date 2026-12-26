import L4YAML.Proofs.Serialization.TraceOf.UniqueBlock
import L4YAML.Proofs.Serialization.TraceOf.Document
open L4YAML L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
namespace L4YAML.Tests.Guards.GrammarReceiptTape

/-- Each non-structural fragment carries its exact original grammar production
and positions, rather than a guessed lexer classification. -/
inductive Neutral : SurfPos → SurfPos → Prop where
  | sep {n c s m} : SSeparate n c s m → Neutral s m
  | inlineSep {s m} : SSeparateInLine s m → Neutral s m
  | indent {n s m} : SIndent n s m → Neutral s m
  | comments {s m} : SSLComments s m → Neutral s m
  | lineComment {s m} : SLComment s m → Neutral s m
  | docPrefix {s m} : SLDocumentPrefix s m → Neutral s m
  | directive {s m} : SLDirective s m → Neutral s m
  | docStart {s m} : SCDirectivesEnd s m → Neutral s m
  | docEnd {s m} : SCDocumentEnd s m → Neutral s m
  | emptyNode {s m} : SENode s m → Neutral s m
  | plain {n c s m} : SNsPlain n c s m → Neutral s m
  | quotedSingle {n c s m} : SCSingleQuoted n c s m → Neutral s m
  | quotedDouble {n c s m} : SCDoubleQuoted n c s m → Neutral s m
  | literal {n s m} : SCLLiteral n s m → Neutral s m
  | folded {n s m} : SCLFolded n s m → Neutral s m
  | tag {s m} : SCNsTagProperty s m → Neutral s m
  | anchor {s m} : SCNsAnchorProperty s m → Neutral s m
  | alias {s m} : SCNsAliasNode s m → Neutral s m
  | dash {s m} : GLit '-' s m → Neutral s m
  | question {s m} : GLit '?' s m → Neutral s m
  | colon {s m} : GLit ':' s m → Neutral s m
  | comma {s m} : GLit ',' s m → Neutral s m

/-- The grammar's exact structural role, with the flow stack at both ends.
true stands for a sequence and false for a mapping. -/
inductive Fragment : SurfPos → SurfPos → List Bool → List Bool → Prop where
  | neutral {s m stack} : Neutral s m → Fragment s m stack stack
  | seqOpen {s m stack} : GLit '[' s m → Fragment s m stack (true :: stack)
  | seqClose {s m stack} : GLit ']' s m → Fragment s m (true :: stack) stack
  | mapOpen {s m stack} : GLit '{' s m → Fragment s m stack (false :: stack)
  | mapClose {s m stack} : GLit '}' s m → Fragment s m (false :: stack) stack

/-- Typed, positioned grammar receipt tape. Concatenation retains the exact
boundary and the actual flow orientation, not just a count. -/
inductive Tape : SurfPos → SurfPos → List Bool → List Bool → Prop where
  | nil {s stack} : Tape s s stack stack
  | atom {s m a b} : Fragment s m a b → Tape s m a b
  | append {s m f a b c} : Tape s m a b → Tape m f b c → Tape s f a c

abbrev Balanced (s m : SurfPos) := ∀ stack, Tape s m stack stack

lemma one {s m} (h : Neutral s m) : Balanced s m := fun _ => .atom (.neutral h)
lemma join {s m f} (a : Balanced s m) (b : Balanced m f) : Balanced s f :=
  fun stack => .append (a stack) (b stack)
lemma surroundSeq {s a b f} (l : GLit '[' s a) (h : Balanced a b) (r : GLit ']' b f) :
    Balanced s f := fun stack => .append (.atom (.seqOpen l)) (.append (h (true::stack)) (.atom (.seqClose r)))
lemma surroundMap {s a b f} (l : GLit '{' s a) (h : Balanced a b) (r : GLit '}' b f) :
    Balanced s f := fun stack => .append (.atom (.mapOpen l)) (.append (h (false::stack)) (.atom (.mapClose r)))

lemma opt {P : SurfPos → SurfPos → Prop} (liftP : ∀ {s m}, P s m → Balanced s m)
    {s m} (h : GOpt P s m) : Balanced s m := by
  cases h with
  | none => exact fun _ => .nil
  | some _ h => exact liftP h
lemma topt {P : TRel} (liftP : ∀ {s m ev}, P s m ev → Balanced s m)
    {s m ev} (h : TOpt P s m ev) : Balanced s m := by
  cases h with
  | none => exact fun _ => .nil
  | some _ _ _ h => exact liftP h
lemma tseq {P Q : TRel} (lp : ∀ {s m ev}, P s m ev → Balanced s m)
    (lq : ∀ {s m ev}, Q s m ev → Balanced s m)
    {s m ev} (h : TSeq P Q s m ev) : Balanced s m := by
  cases h with
  | mk _ _ _ _ _ h1 h2 => exact join (lp h1) (lq h2)
lemma props {n c s m ev} (h : TCNsProperties n c s m ev) : Balanced s m := by
  cases h with
  | tagFirst _ _ _ _ _ h1 h2 =>
    exact join (one (.tag h1.1)) (topt (tseq (fun h => one (.sep h.1)) (fun h => one (.anchor h.1))) h2)
  | anchorFirst _ _ _ _ _ h1 h2 =>
    exact join (one (.anchor h1.1)) (topt (tseq (fun h => one (.sep h.1)) (fun h => one (.tag h.1))) h2)
lemma sepProps {n c s m ev} (h : TOpt (TSeq (Lift (SSeparate n c)) (TCNsProperties n c)) s m ev) : Balanced s m :=
  topt (tseq (fun h => one (.sep h.1)) props) h
lemma propsSep {n c s m ev} (h : TOpt (TSeq (TCNsProperties n c) (Lift (SSeparate n c))) s m ev) : Balanced s m :=
  topt (tseq props (fun h => one (.sep h.1))) h

mutual
lemma tBlockNodeTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TBlockNode n c s m ev → Balanced s m
  | .blockLiteral _ _ _ _ _ _ _ h0 h1 _ h3 _ => join (one (.sep h0)) (join (propsSep h1) (one (.literal h3)))
  | .blockFolded _ _ _ _ _ _ _ h0 h1 _ h3 _ => join (one (.sep h0)) (join (propsSep h1) (one (.folded h3)))
  | .blockSeq _ _ _ _ _ _ _ _ _ h0 h1 h2 => join (sepProps h0) (join (one (.comments h1)) (tBlockSeqEntriesTape h2))
  | .blockMap _ _ _ _ _ _ _ _ _ h0 h1 h2 => join (sepProps h0) (join (one (.comments h1)) (tBlockMapEntriesTape h2))
  | .flowInBlock _ _ _ _ _ _ _ h0 _ h2 h3 => join (one (.sep h0)) (join (tFlowNodeTape h2) (one (.comments h3)))
  | .emptyNode _ _ _ _ h0 => one (.comments h0)
lemma tBlockIndentedTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TBlockIndented n c s m ev → Balanced s m
  | .compactSeq _ _ _ _ _ _ _ h0 h1 => join (one (.indent h0)) (tCompactSeqTape h1)
  | .compactMap _ _ _ _ _ _ _ h0 h1 => join (one (.indent h0)) (tCompactMapTape h1)
  | .node _ _ _ _ _ h0 => tBlockNodeTape h0
  | .empty _ _ _ _ h0 => one (.comments h0)
lemma tBlockSeqEntriesTape {n : Nat} {s m : SurfPos} {ev : List Event} : TBlockSeqEntries n s m ev → Balanced s m
  | .single _ _ _ _ _ _ _ h0 h1 _ h3 => join (one (.indent h0)) (join (one (.dash h1)) (tBlockIndentedTape h3))
  | .cons _ _ _ _ _ _ _ _ h0 h1 _ h3 h4 => join (one (.indent h0)) (join (one (.dash h1)) (join (tBlockIndentedTape h3) (tBlockSeqEntriesTape h4)))
lemma tBlockMapEntryTape {n : Nat} {s m : SurfPos} {ev : List Event} : TBlockMapEntry n s m ev → Balanced s m
  | .explicit _ _ _ _ _ _ _ _ _ h0 _ h2 h3 h4 _ h6 => join (one (.question h0)) (join (tBlockIndentedTape h2) (join (one (.indent h3)) (join (one (.colon h4)) (tBlockIndentedTape h6))))
  | .explicitEmpty _ _ _ _ _ h0 _ h2 => join (one (.question h0)) (tBlockIndentedTape h2)
  | .implicitKeyNode _ _ _ _ _ _ _ h0 h1 h2 => join (tImplicitKeyTape h0) (join (one (.colon h1)) (tBlockNodeTape h2))
  | .implicitKeyEmpty _ _ _ _ _ _ h0 h1 h2 => join (tImplicitKeyTape h0) (join (one (.colon h1)) (one (.comments h2)))
  | .emptyKeyNode _ _ _ _ _ h0 h1 => join (one (.colon h0)) (tBlockNodeTape h1)
  | .emptyKeyEmpty _ _ _ _ h0 h1 => join (one (.colon h0)) (one (.comments h1))
lemma tBlockMapEntriesTape {n : Nat} {s m : SurfPos} {ev : List Event} : TBlockMapEntries n s m ev → Balanced s m
  | .single _ _ _ _ _ h0 h1 => join (one (.indent h0)) (tBlockMapEntryTape h1)
  | .cons _ _ _ _ _ _ _ h0 h1 _ h3 => join (one (.indent h0)) (join (tBlockMapEntryTape h1) (tBlockMapEntriesTape h3))
lemma tCompactSeqTape {n : Nat} {s m : SurfPos} {ev : List Event} : TCompactSeq n s m ev → Balanced s m
  | .mk _ _ _ _ _ _ _ h0 _ h2 h3 => join (one (.dash h0)) (join (tBlockIndentedTape h2) (tCompactSeqTailTape h3))
lemma tCompactSeqTailTape {n : Nat} {s m : SurfPos} {ev : List Event} : TCompactSeqTail n s m ev → Balanced s m
  | .nil _ _ => (fun _ => .nil)
  | .cons _ _ _ _ _ _ _ _ h0 h1 _ h3 h4 => join (one (.indent h0)) (join (one (.dash h1)) (join (tBlockIndentedTape h3) (tCompactSeqTailTape h4)))
lemma tCompactMapTape {n : Nat} {s m : SurfPos} {ev : List Event} : TCompactMap n s m ev → Balanced s m
  | .mk _ _ _ _ _ _ h0 h1 => join (tBlockMapEntryTape h0) (tCompactMapTailTape h1)
lemma tCompactMapTailTape {n : Nat} {s m : SurfPos} {ev : List Event} : TCompactMapTail n s m ev → Balanced s m
  | .nil _ _ => (fun _ => .nil)
  | .cons _ _ _ _ _ _ _ h0 _ h2 h3 => join (one (.indent h0)) (join (tBlockMapEntryTape h2) (tCompactMapTailTape h3))
lemma tImplicitKeyTape {s m : SurfPos} {ev : List Event} : TImplicitKey s m ev → Balanced s m
  | .jsonKey _ _ _ _ h0 h1 => join (tFlowNodeTape h0) (opt (fun h => one (.inlineSep h)) h1)
  | .yamlKey _ _ _ h0 h1 => join (one (.plain h0)) (opt (fun h => one (.inlineSep h)) h1)
lemma tFlowNodeTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowNode n c s m ev → Balanced s m
  | .alias _ _ _ _ _ h0 => one (.alias h0.1)
  | .content _ _ _ _ _ h0 => tFlowContentTape h0
  | .propsContent _ _ _ _ _ _ _ _ h0 h1 _ h3 => join (props h0) (join (one (.sep h1)) (tFlowContentTape h3))
  | .propsEmpty _ _ _ _ _ h0 => props h0
lemma tFlowContentTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowContent n c s m ev → Balanced s m
  | .plain _ _ _ _ h0 => one (.plain h0)
  | .flowSeq _ _ _ _ _ h0 => tFlowSequenceTape h0
  | .flowMap _ _ _ _ _ h0 => tFlowMappingTape h0
  | .singleQ _ _ _ _ h0 => one (.quotedSingle h0)
  | .doubleQ _ _ _ _ h0 => one (.quotedDouble h0)
lemma tCFlowJsonContentTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TCFlowJsonContent n c s m ev → Balanced s m
  | .flowSeq _ _ _ _ _ h0 => tFlowSequenceTape h0
  | .flowMap _ _ _ _ _ h0 => tFlowMappingTape h0
  | .singleQ _ _ _ _ h0 => one (.quotedSingle h0)
  | .doubleQ _ _ _ _ h0 => one (.quotedDouble h0)
lemma tCFlowJsonNodeTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TCFlowJsonNode n c s m ev → Balanced s m
  | .content _ _ _ _ _ h0 => tCFlowJsonContentTape h0
  | .propsContent _ _ _ _ _ _ _ _ h0 h1 h2 => join (props h0) (join (one (.sep h1)) (tCFlowJsonContentTape h2))
lemma tFlowSequenceTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowSequence n c s m ev → Balanced s m
  | .empty _ _ _ _ _ _ h0 h1 h2 => surroundSeq h0 (opt (fun h => one (.sep h)) h1) h2
  | .nonempty _ _ _ _ _ _ _ _ h0 h1 h2 h3 => surroundSeq h0 (join (opt (fun h => one (.sep h)) h1) (tFlowSeqEntriesTape h2)) h3
lemma tFlowSeqEntriesTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowSeqEntries n c s m ev → Balanced s m
  | .single _ _ _ _ _ _ h0 h1 => join (tFlowSeqEntryTape h0) (opt (fun h => one (.sep h)) h1)
  | .consMore _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 => join (tFlowSeqEntryTape h0) (join (opt (fun h => one (.sep h)) h1) (join (one (.comma h2)) (join (opt (fun h => one (.sep h)) h3) (tFlowSeqEntriesTape h4))))
  | .consEnd _ _ _ _ _ _ _ _ h0 h1 h2 h3 => join (tFlowSeqEntryTape h0) (join (opt (fun h => one (.sep h)) h1) (join (one (.comma h2)) (opt (fun h => one (.sep h)) h3)))
lemma tFlowSeqEntryTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowSeqEntry n c s m ev → Balanced s m
  | .node _ _ _ _ _ h0 => tFlowNodeTape h0
  | .pairValue _ _ _ _ _ _ _ _ _ _ h0 h1 _ h3 h4 h5 => join (tFlowNodeTape h0) (join (opt (fun h => one (.sep h)) h1) (join (one (.colon h3)) (join (one (.sep h4)) (tFlowNodeTape h5))))
  | .pairEmpty _ _ _ _ _ _ _ h0 h1 _ h3 => join (tFlowNodeTape h0) (join (opt (fun h => one (.sep h)) h1) (one (.colon h3)))
  | .pairJsonAdjacentValue _ _ _ _ _ _ _ _ _ _ h0 h1 _ h3 h4 h5 => join (tCFlowJsonNodeTape h0) (join (opt (fun h => one (.sep h)) h1) (join (one (.colon h3)) (join (opt (fun h => one (.sep h)) h4) (tFlowNodeTape h5))))
  | .explicitPairJsonAdjacentValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 => join (one (.question h0)) (join (one (.sep h1)) (join (tCFlowJsonNodeTape h2) (join (opt (fun h => one (.sep h)) h3) (join (one (.colon h4)) (join (opt (fun h => one (.sep h)) h5) (tFlowNodeTape h6))))))
  | .explicitPairValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 => join (one (.question h0)) (join (one (.sep h1)) (join (tFlowNodeTape h2) (join (opt (fun h => one (.sep h)) h3) (join (one (.colon h4)) (join (one (.sep h5)) (tFlowNodeTape h6))))))
  | .explicitPairEmpty _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 => join (one (.question h0)) (join (one (.sep h1)) (join (tFlowNodeTape h2) (join (opt (fun h => one (.sep h)) h3) (one (.colon h4)))))
  | .explicitPairKeyOnly _ _ _ _ _ _ _ h0 h1 h2 => join (one (.question h0)) (join (one (.sep h1)) (tFlowNodeTape h2))
  | .explicitPairEmptyNodes _ _ _ _ _ h0 h1 => join (one (.question h0)) (one (.sep h1))
  | .emptyKeyValue _ _ _ _ _ _ _ h0 h1 h2 => join (one (.colon h0)) (join (one (.sep h1)) (tFlowNodeTape h2))
  | .emptyKeyEmpty _ _ _ _ h0 => one (.colon h0)
  | .explicitEmptyKeyValue _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 => join (one (.question h0)) (join (one (.sep h1)) (join (one (.colon h2)) (join (one (.sep h3)) (tFlowNodeTape h4))))
  | .explicitEmptyKeyEmpty _ _ _ _ _ _ h0 h1 h2 => join (one (.question h0)) (join (one (.sep h1)) (one (.colon h2)))
lemma tFlowMappingTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowMapping n c s m ev → Balanced s m
  | .empty _ _ _ _ _ _ h0 h1 h2 => surroundMap h0 (opt (fun h => one (.sep h)) h1) h2
  | .nonempty _ _ _ _ _ _ _ _ h0 h1 h2 h3 => surroundMap h0 (join (opt (fun h => one (.sep h)) h1) (tFlowMapEntriesTape h2)) h3
lemma tFlowMapEntriesTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowMapEntries n c s m ev → Balanced s m
  | .single _ _ _ _ _ _ h0 h1 => join (tFlowMapEntryTape h0) (opt (fun h => one (.sep h)) h1)
  | .consMore _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 => join (tFlowMapEntryTape h0) (join (opt (fun h => one (.sep h)) h1) (join (one (.comma h2)) (join (opt (fun h => one (.sep h)) h3) (tFlowMapEntriesTape h4))))
  | .consEnd _ _ _ _ _ _ _ _ h0 h1 h2 h3 => join (tFlowMapEntryTape h0) (join (opt (fun h => one (.sep h)) h1) (join (one (.comma h2)) (opt (fun h => one (.sep h)) h3)))
lemma tFlowMapEntryTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowMapEntry n c s m ev → Balanced s m
  | .explicitValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 => join (one (.question h0)) (join (one (.sep h1)) (join (tFlowNodeTape h2) (join (opt (fun h => one (.sep h)) h3) (join (one (.colon h4)) (join (one (.sep h5)) (tFlowNodeTape h6))))))
  | .explicitEmpty _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 => join (one (.question h0)) (join (one (.sep h1)) (join (tFlowNodeTape h2) (join (opt (fun h => one (.sep h)) h3) (one (.colon h4)))))
  | .explicitKeyOnly _ _ _ _ _ _ _ h0 h1 h2 => join (one (.question h0)) (join (one (.sep h1)) (tFlowNodeTape h2))
  | .implicitValue _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 => join (tFlowNodeTape h0) (join (opt (fun h => one (.sep h)) h1) (join (one (.colon h2)) (join (one (.sep h3)) (tFlowNodeTape h4))))
  | .implicitEmpty _ _ _ _ _ _ _ h0 h1 h2 => join (tFlowNodeTape h0) (join (opt (fun h => one (.sep h)) h1) (one (.colon h2)))
  | .jsonKeyAdjacentValue _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 => join (tCFlowJsonNodeTape h0) (join (opt (fun h => one (.sep h)) h1) (join (one (.colon h2)) (join (opt (fun h => one (.sep h)) h3) (tFlowNodeTape h4))))
  | .explicitJsonKeyAdjacentValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 => join (one (.question h0)) (join (one (.sep h1)) (join (tCFlowJsonNodeTape h2) (join (opt (fun h => one (.sep h)) h3) (join (one (.colon h4)) (join (opt (fun h => one (.sep h)) h5) (tFlowNodeTape h6))))))
  | .bareKey _ _ _ _ _ h0 => tFlowNodeTape h0
  | .emptyKeyValue _ _ _ _ _ _ _ h0 h1 h2 => join (one (.colon h0)) (join (one (.sep h1)) (tFlowNodeTape h2))
  | .emptyKeyEmpty _ _ _ _ h0 => one (.colon h0)
  | .explicitEmptyNodes _ _ _ _ _ h0 h1 => join (one (.question h0)) (one (.sep h1))
  | .explicitEmptyKeyValue _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 => join (one (.question h0)) (join (one (.sep h1)) (join (one (.colon h2)) (join (one (.sep h3)) (tFlowNodeTape h4))))
  | .explicitEmptyKeyEmpty _ _ _ _ _ _ h0 h1 h2 => join (one (.question h0)) (join (one (.sep h1)) (one (.colon h2)))
end

lemma gstar {P : SurfPos → SurfPos → Prop} (lp : ∀ {s m}, P s m → Balanced s m)
    {s m} (h : GStar P s m) : Balanced s m := by
  induction h with
  | nil => exact fun _ => .nil
  | cons _ _ _ h1 _ ih => exact join (lp h1) ih

lemma tstar {P : TRel} (lp : ∀ {s m ev}, P s m ev → Balanced s m)
    {s m ev} (h : TStar P s m ev) : Balanced s m := by
  induction h with
  | nil => exact fun _ => .nil
  | cons _ _ _ _ _ h1 _ ih => exact join (lp h1) ih

lemma tplus {P : TRel} (lp : ∀ {s m ev}, P s m ev → Balanced s m)
    {s m ev} (h : TPlus P s m ev) : Balanced s m := by
  cases h with
  | mk _ _ _ _ _ h1 h2 => exact join (lp h1) (tstar lp h2)

lemma directiveRun {s m ev} (h : TLDirectiveRun s m ev) : Balanced s m := by
  cases h with
  | plain _ _ _ hp => exact tplus (fun h => one (.directive h.1.1)) hp
  | yaml _ _ _ _ _ _ _ h1 h2 h3 =>
    exact join (tstar (fun h => one (.directive h.1.1)) h1)
      (join (one (.directive h2.1.1)) (tstar (fun h => one (.directive h.1.1)) h3))

lemma bareDoc {s m ev} (h : TLBareDocument s m ev) : Balanced s m := by
  cases h with
  | mk _ _ _ hn _ => exact tBlockNodeTape hn

lemma explicitBody {s m ev} (h : TLExplicitBody s m ev) : Balanced s m := by
  cases h with
  | left _ _ _ hb => exact bareDoc hb
  | right _ _ _ he => exact tseq (fun h => one (.emptyNode h.1)) (fun h => one (.comments h.1)) he

lemma explicitDoc {s m ev} (h : TLExplicitDocument s m ev) : Balanced s m := by
  cases h with
  | withContent _ _ _ _ hd hb => exact join (one (.docStart hd)) (explicitBody hb)

lemma directiveDoc {s m ev} (h : TLDirectiveDocument s m ev) : Balanced s m := by
  cases h with
  | mk _ _ _ _ _ _ hr hd hb =>
    exact join (directiveRun hr) (join (one (.docStart hd)) (explicitBody hb))

lemma anyDoc {s m ev} (h : TLAnyDocument s m ev) : Balanced s m := by
  cases h with
  | directive _ _ _ hd => exact directiveDoc hd
  | explicit _ _ _ he => exact explicitDoc he
  | bare _ _ _ hb => exact bareDoc hb

lemma suffixDoc {s m ev} (h : TLDocumentSuffix s m ev) : Balanced s m := by
  cases h with
  | mk _ _ _ hd hc => exact join (one (.docEnd hd)) (one (.comments hc))

lemma stream {s m ev} (h : TLYamlStream s m ev) : Balanced s m := by
  induction h with
  | single _ _ _ _ _ _ hp hd hs =>
    exact join (one (.docPrefix hp)) (join (topt anyDoc hd) (tstar suffixDoc hs))
  | suffixContinue _ _ _ _ _ _ _ _ _ _ _ hs hc hd ht ih =>
    exact join ih (join (tplus suffixDoc hs) (join (gstar (fun h => one (.lineComment h)) hc)
      (join (topt anyDoc hd) (tstar suffixDoc ht))))
  | implicitContinue _ _ _ _ _ _ _ _ _ hc hd ht ih =>
    exact join ih (join (gstar (fun h => one (.lineComment h)) hc)
      (join (topt explicitDoc hd) (tstar suffixDoc ht)))

/-- All original grammar members have an exact, typed, balanced lexical tape.
No Boolean mirror and no scanner cursor assumptions. -/
theorem trace_receipt {input : String} {ev : List Event} (h : TraceOf input ev) :
    ∃ col, Tape ⟨input.toList,0⟩ ⟨[],col⟩ [] [] := by
  obtain ⟨col,h⟩ := h
  exact ⟨col,stream h []⟩

#print axioms trace_receipt
end L4YAML.Tests.Guards.GrammarReceiptTape
