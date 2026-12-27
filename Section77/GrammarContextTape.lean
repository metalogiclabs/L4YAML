import GrammarReceiptTape
open L4YAML L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
namespace L4YAML.Tests.Guards.GrammarContextTape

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
  | quotedSingle {n c s m} : SCSingleQuoted n c s m → NotQuote m → Neutral s m
  | quotedDouble {n c s m} : SCDoubleQuoted n c s m → Neutral s m
  | literal {n s m} : SCLLiteral n s m → BlockScalarEnd (SCLLiteral n) n s m → Neutral s m
  | folded {n s m} : SCLFolded n s m → BlockScalarEnd (SCLFolded n) n s m → Neutral s m
  | tag {s m} : SCNsTagProperty s m → TagStop m → Neutral s m
  | anchor {s m} : SCNsAnchorProperty s m → Neutral s m
  | alias {s m} : SCNsAliasNode s m → Neutral s m
  | dash {s m} : GLit '-' s m → Neutral s m
  | question {s m} : GLit '?' s m → Neutral s m
  | colon {s m} : GLit ':' s m → Neutral s m
  | comma {s m} : GLit ',' s m → Neutral s m

def inside (c : YamlContext) : Bool :=
  match c with
  | .flowIn | .flowKey => true
  | _ => false

@[simp] lemma inside_inFlowCtx (c : YamlContext) : inside (inFlowCtx c) = true := by
  cases c <;> rfl

/-- The grammar's exact structural role, with the flow stack at both ends.
true stands for a sequence and false for a mapping. -/
inductive Fragment : SurfPos → SurfPos → List Bool → List Bool → Prop where
  | neutral {s m stack} : Neutral s m → Fragment s m stack stack
  | plain {n c s m stack} : SNsPlain n c s m → (!stack.isEmpty) = inside c → Fragment s m stack stack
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

abbrev Balanced (mode : Bool) (s m : SurfPos) :=
  ∀ stack, (!stack.isEmpty) = mode → Tape s m stack stack

lemma one {mode s m} (h : Neutral s m) : Balanced mode s m := fun _ _ => .atom (.neutral h)
lemma onePlain {n c s m} (h : SNsPlain n c s m) : Balanced (inside c) s m :=
  fun _ hm => .atom (.plain h hm)
lemma join {mode s m f} (a : Balanced mode s m) (b : Balanced mode m f) : Balanced mode s f :=
  fun stack hm => .append (a stack hm) (b stack hm)
lemma surroundSeq {mode s a b f} (l : GLit '[' s a) (h : Balanced true a b) (r : GLit ']' b f) :
    Balanced mode s f := fun stack _ => .append (.atom (.seqOpen l)) (.append (h (true::stack) rfl) (.atom (.seqClose r)))
lemma surroundMap {mode s a b f} (l : GLit '{' s a) (h : Balanced true a b) (r : GLit '}' b f) :
    Balanced mode s f := fun stack _ => .append (.atom (.mapOpen l)) (.append (h (false::stack) rfl) (.atom (.mapClose r)))

lemma opt {mode : Bool} {P : SurfPos → SurfPos → Prop} (liftP : ∀ {s m}, P s m → Balanced mode s m)
    {s m} (h : GOpt P s m) : Balanced mode s m := by
  cases h with
  | none => exact fun _ _ => .nil
  | some _ h => exact liftP h
lemma topt {mode : Bool} {P : TRel} (liftP : ∀ {s m ev}, P s m ev → Balanced mode s m)
    {s m ev} (h : TOpt P s m ev) : Balanced mode s m := by
  cases h with
  | none => exact fun _ _ => .nil
  | some _ _ _ h => exact liftP h
lemma tseq {mode : Bool} {P Q : TRel} (lp : ∀ {s m ev}, P s m ev → Balanced mode s m)
    (lq : ∀ {s m ev}, Q s m ev → Balanced mode s m)
    {s m ev} (h : TSeq P Q s m ev) : Balanced mode s m := by
  cases h with
  | mk _ _ _ _ _ h1 h2 => exact join (lp h1) (lq h2)

/-- Only positive-column boundaries can be the end of a tag or quoted node.
At such a boundary the original derivation must have excluded a longer lexical
token. The tape records that evidence instead of re-guessing maximality. -/
def SafeEnd (p : SurfPos) : Prop := 0 < p.col → TagStop p ∧ NotQuote p

lemma safeSepHead {s : SurfPos} (h : SepHead s) : SafeEnd s := by
  intro hc
  refine ⟨sepHead_tagStop h,?_⟩
  intro r col he
  cases he
  simp [SepHead] at h

lemma safeEndShape {s : SurfPos} (h : EndShape s) : SafeEnd s := by
  intro hc
  rcases h with hz | hn
  · omega
  · obtain ⟨cs,k⟩ := s
    cases cs with
    | nil => exact ⟨by simp [TagStop],by intro r col h; cases h⟩
    | cons x r =>
      have hbad : x ≠ '!' ∧ x ≠ '<' ∧ x ≠ '\'' := by
        refine ⟨?_,?_,?_⟩ <;> intro hx <;> subst x <;> exact hn _ (GChar.mk _ _ _ (by decide))
      exact ⟨⟨hbad.1,hbad.2.1⟩,by intro r' k' he; cases he; exact hbad.2.2 rfl⟩

lemma safeSep {n c s m} (h : SSeparate n c s m) : SafeEnd s :=
  fun hc => safeSepHead (sep_sepHead h hc) hc

lemma safeComments {s m} (h : SSLComments s m) : SafeEnd s :=
  fun hc => by
    rcases sslComments_shape' h with ⟨_, hz⟩ | he
    · omega
    · exact safeSepHead he hc

lemma safeInline {s m} (h : SSeparateInLine s m) : SafeEnd s :=
  safeSep (n:=0) (c:=.blockKey) h

lemma safeIndent {n s m} (h : SIndent n s m) (hs : SafeEnd m) : SafeEnd s := by
  cases h with
  | zero => exact hs
  | succ => exact safeSepHead (by simp [SepHead])

lemma safeOptSep {n c s m} (h : GOpt (SSeparate n c) s m) (hm : SafeEnd m) : SafeEnd s := by
  cases h with
  | none => exact hm
  | some _ h => exact safeSep h

lemma safeOptInline {s m} (h : GOpt SSeparateInLine s m) (hm : SafeEnd m) : SafeEnd s := by
  cases h with
  | none => exact hm
  | some _ h => exact safeInline h

lemma safeLiteral {ch : Char} {s m} (h : GLit ch s m)
    (hc : ch ≠ '!' ∧ ch ≠ '<' ∧ ch ≠ '\'') : SafeEnd s := by
  cases h
  intro _
  refine ⟨⟨hc.1,hc.2.1⟩,?_⟩
  intro r col he
  cases he
  exact hc.2.2 rfl

lemma safeDash {s m} (h : GLit '-' s m) : SafeEnd s := safeLiteral h (by decide)
lemma safeQuestion {s m} (h : GLit '?' s m) : SafeEnd s := safeLiteral h (by decide)
lemma safeColon {s m} (h : GLit ':' s m) : SafeEnd s := safeLiteral h (by decide)
lemma safeComma {s m} (h : GLit ',' s m) : SafeEnd s := safeLiteral h (by decide)
lemma safeSeqClose {s m} (h : GLit ']' s m) : SafeEnd s := safeLiteral h (by decide)
lemma safeMapClose {s m} (h : GLit '}' s m) : SafeEnd s := safeLiteral h (by decide)
lemma safeBlockLiteral' {n s m} (h : SCLLiteral n s m) : SafeEnd s := by
  cases h
  intro _
  exact ⟨by simp [TagStop], by intro r k he; cases he⟩

lemma safeBlockFolded {n s m} (h : SCLFolded n s m) : SafeEnd s := by
  cases h
  intro _
  exact ⟨by simp [TagStop], by intro r k he; cases he⟩

lemma safeBlockNode {n c s m e} (h : TBlockNode n c s m e) : SafeEnd m := safeEndShape (endNode h)
lemma safeBlockIndented {n c s m e} (h : TBlockIndented n c s m e) : SafeEnd m := safeEndShape (endIndented h)
lemma safeBlockMapEntry {n s m e} (h : TBlockMapEntry n s m e) : SafeEnd m := safeEndShape (endMapEntry h)
lemma safeBlockSeqEntries {n s m e} (h : TBlockSeqEntries n s m e) : SafeEnd m := safeEndShape (endSeqEntries h)
lemma safeBlockMapEntries {n s m e} (h : TBlockMapEntries n s m e) : SafeEnd m := safeEndShape (endMapEntries h)
lemma safeCompactSeq {n s m e} (h : TCompactSeq n s m e) : SafeEnd m := safeEndShape (endCompactSeq h)
lemma safeCompactMap {n s m e} (h : TCompactMap n s m e) : SafeEnd m := safeEndShape (endCompactMap h)

lemma safeTag {s m : SurfPos} (h : SCNsTagProperty s m) (hm : SafeEnd m) : TagStop m :=
  (hm (by have := tag_col h; omega)).1

lemma safeSingle {n c s m} (h : SCSingleQuoted n c s m) (hm : SafeEnd m) : NotQuote m :=
  (hm (by cases h; cases ‹GLit '\'' _ m›; simp)).2

macro "safe_boundary" : tactic => `(tactic|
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

lemma props {mode : Bool} {n c s m ev} (h : TCNsProperties n c s m ev) (hm : SafeEnd m) : Balanced mode s m := by
  cases h with
  | tagFirst _ _ _ _ _ h1 h2 =>
    cases h2 with
    | none => exact one (.tag h1.1 (safeTag h1.1 hm))
    | some _ _ _ hu =>
      cases hu with
      | mk _ _ _ _ _ hs ha =>
        exact join (one (.tag h1.1 (safeTag h1.1 (safeSep hs.1))))
          (join (one (.sep hs.1)) (one (.anchor ha.1)))
  | anchorFirst _ _ _ _ _ h1 h2 =>
    cases h2 with
    | none => exact one (.anchor h1.1)
    | some _ _ _ hu =>
      cases hu with
      | mk _ _ _ _ _ hs ht =>
        exact join (one (.anchor h1.1))
          (join (one (.sep hs.1)) (one (.tag ht.1 (safeTag ht.1 hm))))

lemma sepProps {mode : Bool} {n c s m ev} (h : TOpt (TSeq (Lift (SSeparate n c)) (TCNsProperties n c)) s m ev)
    (hm : SafeEnd m) : Balanced mode s m := by
  cases h with
  | none => exact fun _ _ => .nil
  | some _ _ _ hu => cases hu with
    | mk _ _ _ _ _ hs hp => exact join (one (.sep hs.1)) (props hp hm)
lemma propsSep {mode : Bool} {n c s m ev} (h : TOpt (TSeq (TCNsProperties n c) (Lift (SSeparate n c))) s m ev) : Balanced mode s m := by
  cases h with
  | none => exact fun _ _ => .nil
  | some _ _ _ hu => cases hu with
    | mk _ _ _ _ _ hp hs => exact join (props hp (safeSep hs.1)) (one (.sep hs.1))

mutual
lemma tBlockNodeTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TBlockNode n c s m ev → SafeEnd m → Balanced false s m
  | .blockLiteral _ _ _ _ _ _ _ h0 h1 _ h3 h4, hm => join (one (.sep h0)) (join (propsSep h1) (one (.literal h3 h4)))
  | .blockFolded _ _ _ _ _ _ _ h0 h1 _ h3 h4, hm => join (one (.sep h0)) (join (propsSep h1) (one (.folded h3 h4)))
  | .blockSeq _ _ _ _ _ _ _ _ _ h0 h1 h2, hm => join (sepProps h0 (by safe_boundary)) (join (one (.comments h1)) (tBlockSeqEntriesTape h2 (by safe_boundary)))
  | .blockMap _ _ _ _ _ _ _ _ _ h0 h1 h2, hm => join (sepProps h0 (by safe_boundary)) (join (one (.comments h1)) (tBlockMapEntriesTape h2 (by safe_boundary)))
  | .flowInBlock _ _ _ _ _ _ _ h0 _ h2 h3, hm => join (one (.sep h0)) (join (tFlowNodeTape h2 (by safe_boundary)) (one (.comments h3)))
  | .emptyNode _ _ _ _ h0, hm => one (.comments h0)
lemma tBlockIndentedTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TBlockIndented n c s m ev → SafeEnd m → Balanced false s m
  | .compactSeq _ _ _ _ _ _ _ h0 h1, hm => join (one (.indent h0)) (tCompactSeqTape h1 (by safe_boundary))
  | .compactMap _ _ _ _ _ _ _ h0 h1, hm => join (one (.indent h0)) (tCompactMapTape h1 (by safe_boundary))
  | .node _ _ _ _ _ h0, hm => tBlockNodeTape h0 (by safe_boundary)
  | .empty _ _ _ _ h0, hm => one (.comments h0)
lemma tBlockSeqEntriesTape {n : Nat} {s m : SurfPos} {ev : List Event} : TBlockSeqEntries n s m ev → SafeEnd m → Balanced false s m
  | .single _ _ _ _ _ _ _ h0 h1 _ h3, hm => join (one (.indent h0)) (join (one (.dash h1)) (tBlockIndentedTape h3 (by safe_boundary)))
  | .cons _ _ _ _ _ _ _ _ h0 h1 _ h3 h4, hm => join (one (.indent h0)) (join (one (.dash h1)) (join (tBlockIndentedTape h3 (by safe_boundary)) (tBlockSeqEntriesTape h4 (by safe_boundary))))
lemma tBlockMapEntryTape {n : Nat} {s m : SurfPos} {ev : List Event} : TBlockMapEntry n s m ev → SafeEnd m → Balanced false s m
  | .explicit _ _ _ _ _ _ _ _ _ h0 _ h2 h3 h4 _ h6, hm => join (one (.question h0)) (join (tBlockIndentedTape h2 (by safe_boundary)) (join (one (.indent h3)) (join (one (.colon h4)) (tBlockIndentedTape h6 (by safe_boundary)))))
  | .explicitEmpty _ _ _ _ _ h0 _ h2, hm => join (one (.question h0)) (tBlockIndentedTape h2 (by safe_boundary))
  | .implicitKeyNode _ _ _ _ _ _ _ h0 h1 h2, hm => join (tImplicitKeyTape h0 (by safe_boundary)) (join (one (.colon h1)) (tBlockNodeTape h2 (by safe_boundary)))
  | .implicitKeyEmpty _ _ _ _ _ _ h0 h1 h2, hm => join (tImplicitKeyTape h0 (by safe_boundary)) (join (one (.colon h1)) (one (.comments h2)))
  | .emptyKeyNode _ _ _ _ _ h0 h1, hm => join (one (.colon h0)) (tBlockNodeTape h1 (by safe_boundary))
  | .emptyKeyEmpty _ _ _ _ h0 h1, hm => join (one (.colon h0)) (one (.comments h1))
lemma tBlockMapEntriesTape {n : Nat} {s m : SurfPos} {ev : List Event} : TBlockMapEntries n s m ev → SafeEnd m → Balanced false s m
  | .single _ _ _ _ _ h0 h1, hm => join (one (.indent h0)) (tBlockMapEntryTape h1 (by safe_boundary))
  | .cons _ _ _ _ _ _ _ h0 h1 _ h3, hm => join (one (.indent h0)) (join (tBlockMapEntryTape h1 (by safe_boundary)) (tBlockMapEntriesTape h3 (by safe_boundary)))
lemma tCompactSeqTape {n : Nat} {s m : SurfPos} {ev : List Event} : TCompactSeq n s m ev → SafeEnd m → Balanced false s m
  | .mk _ _ _ _ _ _ _ h0 _ h2 h3, hm => join (one (.dash h0)) (join (tBlockIndentedTape h2 (by safe_boundary)) (tCompactSeqTailTape h3 (by safe_boundary)))
lemma tCompactSeqTailTape {n : Nat} {s m : SurfPos} {ev : List Event} : TCompactSeqTail n s m ev → SafeEnd m → Balanced false s m
  | .nil _ _, hm => (fun _ _ => .nil)
  | .cons _ _ _ _ _ _ _ _ h0 h1 _ h3 h4, hm => join (one (.indent h0)) (join (one (.dash h1)) (join (tBlockIndentedTape h3 (by safe_boundary)) (tCompactSeqTailTape h4 (by safe_boundary))))
lemma tCompactMapTape {n : Nat} {s m : SurfPos} {ev : List Event} : TCompactMap n s m ev → SafeEnd m → Balanced false s m
  | .mk _ _ _ _ _ _ h0 h1, hm => join (tBlockMapEntryTape h0 (by safe_boundary)) (tCompactMapTailTape h1 (by safe_boundary))
lemma tCompactMapTailTape {n : Nat} {s m : SurfPos} {ev : List Event} : TCompactMapTail n s m ev → SafeEnd m → Balanced false s m
  | .nil _ _, hm => (fun _ _ => .nil)
  | .cons _ _ _ _ _ _ _ h0 _ h2 h3, hm => join (one (.indent h0)) (join (tBlockMapEntryTape h2 (by safe_boundary)) (tCompactMapTailTape h3 (by safe_boundary)))
lemma tImplicitKeyTape {s m : SurfPos} {ev : List Event} : TImplicitKey s m ev → SafeEnd m → Balanced false s m
  | .jsonKey _ _ _ _ h0 h1 _, hm => join (tFlowNodeTape h0 (by safe_boundary)) (opt (fun h => one (.inlineSep h)) h1)
  | .yamlKey _ _ _ h0 h1 _, hm => join (onePlain h0) (opt (fun h => one (.inlineSep h)) h1)
lemma tFlowNodeTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowNode n c s m ev → SafeEnd m → Balanced (inside c) s m
  | .alias _ _ _ _ _ h0, hm => one (.alias h0.1)
  | .content _ _ _ _ _ h0, hm => tFlowContentTape h0 (by safe_boundary)
  | .propsContent _ _ _ _ _ _ _ _ h0 h1 _ h3, hm => join (props h0 (by safe_boundary)) (join (one (.sep h1)) (tFlowContentTape h3 (by safe_boundary)))
  | .propsEmpty _ _ _ _ _ h0, hm => props h0 (by safe_boundary)
lemma tFlowContentTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowContent n c s m ev → SafeEnd m → Balanced (inside c) s m
  | .plain _ _ _ _ h0, hm => onePlain h0
  | .flowSeq _ _ _ _ _ h0, hm => tFlowSequenceTape h0 (by safe_boundary)
  | .flowMap _ _ _ _ _ h0, hm => tFlowMappingTape h0 (by safe_boundary)
  | .singleQ _ _ _ _ h0, hm => one (.quotedSingle h0 (safeSingle h0 (by safe_boundary)))
  | .doubleQ _ _ _ _ h0, hm => one (.quotedDouble h0)
lemma tCFlowJsonContentTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TCFlowJsonContent n c s m ev → SafeEnd m → Balanced (inside c) s m
  | .flowSeq _ _ _ _ _ h0, hm => tFlowSequenceTape h0 (by safe_boundary)
  | .flowMap _ _ _ _ _ h0, hm => tFlowMappingTape h0 (by safe_boundary)
  | .singleQ _ _ _ _ h0, hm => one (.quotedSingle h0 (safeSingle h0 (by safe_boundary)))
  | .doubleQ _ _ _ _ h0, hm => one (.quotedDouble h0)
lemma tCFlowJsonNodeTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TCFlowJsonNode n c s m ev → SafeEnd m → Balanced (inside c) s m
  | .content _ _ _ _ _ h0, hm => tCFlowJsonContentTape h0 (by safe_boundary)
  | .propsContent _ _ _ _ _ _ _ _ h0 h1 h2, hm => join (props h0 (by safe_boundary)) (join (one (.sep h1)) (tCFlowJsonContentTape h2 (by safe_boundary)))
lemma tFlowSequenceTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowSequence n c s m ev → SafeEnd m → Balanced (inside c) s m
  | .empty _ _ _ _ _ _ h0 h1 h2, hm => surroundSeq h0 (opt (fun h => one (.sep h)) h1) h2
  | .nonempty _ _ _ _ _ _ _ _ h0 h1 h2 h3, hm => surroundSeq h0 (join (opt (fun h => one (.sep h)) h1) ((by simpa only [inside_inFlowCtx] using tFlowSeqEntriesTape h2 (by safe_boundary)))) h3
lemma tFlowSeqEntriesTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowSeqEntries n c s m ev → SafeEnd m → Balanced (inside c) s m
  | .single _ _ _ _ _ _ h0 h1, hm => join (tFlowSeqEntryTape h0 (by safe_boundary)) (opt (fun h => one (.sep h)) h1)
  | .consMore _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm => join (tFlowSeqEntryTape h0 (safeOptSep h1 (safeComma h2))) (join (opt (fun h => one (.sep h)) h1) (join (one (.comma h2)) (join (opt (fun h => one (.sep h)) h3) (tFlowSeqEntriesTape h4 (by safe_boundary)))))
  | .consEnd _ _ _ _ _ _ _ _ h0 h1 h2 h3, hm => join (tFlowSeqEntryTape h0 (safeOptSep h1 (safeComma h2))) (join (opt (fun h => one (.sep h)) h1) (join (one (.comma h2)) (opt (fun h => one (.sep h)) h3)))
lemma tFlowSeqEntryTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowSeqEntry n c s m ev → SafeEnd m → Balanced (inside c) s m
  | .node _ _ _ _ _ h0, hm => tFlowNodeTape h0 (by safe_boundary)
  | .pairValue _ _ _ _ _ _ _ _ _ _ h0 h1 _ _ h3 h4 h5, hm => join (tFlowNodeTape h0 (safeOptSep h1 (safeColon h3))) (join (opt (fun h => one (.sep h)) h1) (join (one (.colon h3)) (join (one (.sep h4)) (tFlowNodeTape h5 (by safe_boundary)))))
  | .pairEmpty _ _ _ _ _ _ _ h0 h1 _ _ h3, hm => join (tFlowNodeTape h0 (safeOptSep h1 (safeColon h3))) (join (opt (fun h => one (.sep h)) h1) (one (.colon h3)))
  | .pairJsonAdjacentValue _ _ _ _ _ _ _ _ _ _ h0 h1 _ _ h3 h4 h5, hm => join (tCFlowJsonNodeTape h0 (safeOptSep h1 (safeColon h3))) (join (opt (fun h => one (.sep h)) h1) (join (one (.colon h3)) (join (opt (fun h => one (.sep h)) h4) (tFlowNodeTape h5 (by safe_boundary)))))
  | .explicitPairJsonAdjacentValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6, hm => join (one (.question h0)) (join (one (.sep h1)) (join (tCFlowJsonNodeTape h2 (safeOptSep h3 (safeColon h4))) (join (opt (fun h => one (.sep h)) h3) (join (one (.colon h4)) (join (opt (fun h => one (.sep h)) h5) (tFlowNodeTape h6 (by safe_boundary)))))))
  | .explicitPairValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6, hm => join (one (.question h0)) (join (one (.sep h1)) (join (tFlowNodeTape h2 (safeOptSep h3 (safeColon h4))) (join (opt (fun h => one (.sep h)) h3) (join (one (.colon h4)) (join (one (.sep h5)) (tFlowNodeTape h6 (by safe_boundary)))))))
  | .explicitPairEmpty _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm => join (one (.question h0)) (join (one (.sep h1)) (join (tFlowNodeTape h2 (safeOptSep h3 (safeColon h4))) (join (opt (fun h => one (.sep h)) h3) (one (.colon h4)))))
  | .explicitPairKeyOnly _ _ _ _ _ _ _ h0 h1 h2, hm => join (one (.question h0)) (join (one (.sep h1)) (tFlowNodeTape h2 (by safe_boundary)))
  | .explicitPairEmptyNodes _ _ _ _ _ h0 h1, hm => join (one (.question h0)) (one (.sep h1))
  | .emptyKeyValue _ _ _ _ _ _ _ h0 h1 h2, hm => join (one (.colon h0)) (join (one (.sep h1)) (tFlowNodeTape h2 (by safe_boundary)))
  | .emptyKeyEmpty _ _ _ _ h0, hm => one (.colon h0)
  | .explicitEmptyKeyValue _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm => join (one (.question h0)) (join (one (.sep h1)) (join (one (.colon h2)) (join (one (.sep h3)) (tFlowNodeTape h4 (by safe_boundary)))))
  | .explicitEmptyKeyEmpty _ _ _ _ _ _ h0 h1 h2, hm => join (one (.question h0)) (join (one (.sep h1)) (one (.colon h2)))
lemma tFlowMappingTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowMapping n c s m ev → SafeEnd m → Balanced (inside c) s m
  | .empty _ _ _ _ _ _ h0 h1 h2, hm => surroundMap h0 (opt (fun h => one (.sep h)) h1) h2
  | .nonempty _ _ _ _ _ _ _ _ h0 h1 h2 h3, hm => surroundMap h0 (join (opt (fun h => one (.sep h)) h1) ((by simpa only [inside_inFlowCtx] using tFlowMapEntriesTape h2 (by safe_boundary)))) h3
lemma tFlowMapEntriesTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowMapEntries n c s m ev → SafeEnd m → Balanced (inside c) s m
  | .single _ _ _ _ _ _ h0 h1, hm => join (tFlowMapEntryTape h0 (by safe_boundary)) (opt (fun h => one (.sep h)) h1)
  | .consMore _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm => join (tFlowMapEntryTape h0 (safeOptSep h1 (safeComma h2))) (join (opt (fun h => one (.sep h)) h1) (join (one (.comma h2)) (join (opt (fun h => one (.sep h)) h3) (tFlowMapEntriesTape h4 (by safe_boundary)))))
  | .consEnd _ _ _ _ _ _ _ _ h0 h1 h2 h3, hm => join (tFlowMapEntryTape h0 (safeOptSep h1 (safeComma h2))) (join (opt (fun h => one (.sep h)) h1) (join (one (.comma h2)) (opt (fun h => one (.sep h)) h3)))
lemma tFlowMapEntryTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowMapEntry n c s m ev → SafeEnd m → Balanced (inside c) s m
  | .explicitValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6, hm => join (one (.question h0)) (join (one (.sep h1)) (join (tFlowNodeTape h2 (safeOptSep h3 (safeColon h4))) (join (opt (fun h => one (.sep h)) h3) (join (one (.colon h4)) (join (one (.sep h5)) (tFlowNodeTape h6 (by safe_boundary)))))))
  | .explicitEmpty _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm => join (one (.question h0)) (join (one (.sep h1)) (join (tFlowNodeTape h2 (safeOptSep h3 (safeColon h4))) (join (opt (fun h => one (.sep h)) h3) (one (.colon h4)))))
  | .explicitKeyOnly _ _ _ _ _ _ _ h0 h1 h2, hm => join (one (.question h0)) (join (one (.sep h1)) (tFlowNodeTape h2 (by safe_boundary)))
  | .implicitValue _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm => join (tFlowNodeTape h0 (safeOptSep h1 (safeColon h2))) (join (opt (fun h => one (.sep h)) h1) (join (one (.colon h2)) (join (one (.sep h3)) (tFlowNodeTape h4 (by safe_boundary)))))
  | .implicitEmpty _ _ _ _ _ _ _ h0 h1 h2, hm => join (tFlowNodeTape h0 (safeOptSep h1 (safeColon h2))) (join (opt (fun h => one (.sep h)) h1) (one (.colon h2)))
  | .jsonKeyAdjacentValue _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm => join (tCFlowJsonNodeTape h0 (safeOptSep h1 (safeColon h2))) (join (opt (fun h => one (.sep h)) h1) (join (one (.colon h2)) (join (opt (fun h => one (.sep h)) h3) (tFlowNodeTape h4 (by safe_boundary)))))
  | .explicitJsonKeyAdjacentValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6, hm => join (one (.question h0)) (join (one (.sep h1)) (join (tCFlowJsonNodeTape h2 (safeOptSep h3 (safeColon h4))) (join (opt (fun h => one (.sep h)) h3) (join (one (.colon h4)) (join (opt (fun h => one (.sep h)) h5) (tFlowNodeTape h6 (by safe_boundary)))))))
  | .bareKey _ _ _ _ _ h0, hm => tFlowNodeTape h0 (by safe_boundary)
  | .emptyKeyValue _ _ _ _ _ _ _ h0 h1 h2, hm => join (one (.colon h0)) (join (one (.sep h1)) (tFlowNodeTape h2 (by safe_boundary)))
  | .emptyKeyEmpty _ _ _ _ h0, hm => one (.colon h0)
  | .explicitEmptyNodes _ _ _ _ _ h0 h1, hm => join (one (.question h0)) (one (.sep h1))
  | .explicitEmptyKeyValue _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm => join (one (.question h0)) (join (one (.sep h1)) (join (one (.colon h2)) (join (one (.sep h3)) (tFlowNodeTape h4 (by safe_boundary)))))
  | .explicitEmptyKeyEmpty _ _ _ _ _ _ h0 h1 h2, hm => join (one (.question h0)) (join (one (.sep h1)) (one (.colon h2)))
end

lemma gstar {mode : Bool} {P : SurfPos → SurfPos → Prop} (lp : ∀ {s m}, P s m → Balanced mode s m)
    {s m} (h : GStar P s m) : Balanced mode s m := by
  induction h with
  | nil => exact fun _ _ => .nil
  | cons _ _ _ h1 _ ih => exact join (lp h1) ih

lemma tstar {mode : Bool} {P : TRel} (lp : ∀ {s m ev}, P s m ev → Balanced mode s m)
    {s m ev} (h : TStar P s m ev) : Balanced mode s m := by
  induction h with
  | nil => exact fun _ _ => .nil
  | cons _ _ _ _ _ h1 _ ih => exact join (lp h1) ih

lemma tplus {mode : Bool} {P : TRel} (lp : ∀ {s m ev}, P s m ev → Balanced mode s m)
    {s m ev} (h : TPlus P s m ev) : Balanced mode s m := by
  cases h with
  | mk _ _ _ _ _ h1 h2 => exact join (lp h1) (tstar lp h2)

lemma directiveRun {s m ev} (h : TLDirectiveRun s m ev) : Balanced false s m := by
  cases h with
  | plain _ _ _ hp => exact tplus (fun h => one (.directive h.1.1)) hp
  | yaml _ _ _ _ _ _ _ h1 h2 h3 =>
    exact join (tstar (fun h => one (.directive h.1.1)) h1)
      (join (one (.directive h2.1.1)) (tstar (fun h => one (.directive h.1.1)) h3))

lemma bareDoc {s m ev} (h : TLBareDocument s m ev) : Balanced false s m := by
  cases h with
  | mk _ _ _ hn _ => exact tBlockNodeTape hn (safeBlockNode hn)

lemma explicitBody {s m ev} (h : TLExplicitBody s m ev) : Balanced false s m := by
  cases h with
  | left _ _ _ hb => exact bareDoc hb
  | right _ _ _ he => exact tseq (fun h => one (.emptyNode h.1)) (fun h => one (.comments h.1)) he

lemma explicitDoc {s m ev} (h : TLExplicitDocument s m ev) : Balanced false s m := by
  cases h with
  | withContent _ _ _ _ hd hb => exact join (one (.docStart hd)) (explicitBody hb)

lemma directiveDoc {s m ev} (h : TLDirectiveDocument s m ev) : Balanced false s m := by
  cases h with
  | mk _ _ _ _ _ _ hr hd hb =>
    exact join (directiveRun hr) (join (one (.docStart hd)) (explicitBody hb))

lemma anyDoc {s m ev} (h : TLAnyDocument s m ev) : Balanced false s m := by
  cases h with
  | directive _ _ _ hd => exact directiveDoc hd
  | explicit _ _ _ he => exact explicitDoc he
  | bare _ _ _ hb => exact bareDoc hb

lemma suffixDoc {s m ev} (h : TLDocumentSuffix s m ev) : Balanced false s m := by
  cases h with
  | mk _ _ _ hd hc => exact join (one (.docEnd hd)) (one (.comments hc))

lemma stream {s m ev} (h : TLYamlStream s m ev) : Balanced false s m := by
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
  exact ⟨col,stream h [] rfl⟩

#print axioms trace_receipt
end L4YAML.Tests.Guards.GrammarContextTape
