import GrammarLayoutSchedule
import GrammarRenewalNative
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.Acceptance
open L4YAML.Tests.Guards.GrammarLayoutSchedule L4YAML.Tests.Guards.GrammarEntryRenewal
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedBodyCursor
open L4YAML.Tests.Guards.GrammarLicensedDispatch L4YAML.Tests.Guards.GrammarLicensedKeyExec
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant add Licensed)
open L4YAML.Tests.Guards.GrammarBlockOwnerNative L4YAML.Tests.Guards.GrammarBlockOwnerWarrant
open L4YAML.Tests.Guards.GrammarBlockKeySource L4YAML.Tests.Guards.GrammarBlockPlainReplay
open L4YAML.Tests.Guards.GrammarBlockPlainSource L4YAML.Tests.Guards.GrammarBlockPlainOwnerStop
open L4YAML.Tests.Guards.GrammarBlockPlainOwnedReplay
open L4YAML.Tests.Guards.GrammarBlockSuccessfulPart L4YAML.Tests.Guards.GrammarDocumentEndCut
open L4YAML.Tests.Guards.GrammarAtomicBoundary L4YAML.Tests.Guards.FlowPlainExactMarker
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarRenewalNative (NativePhase)
open L4YAML.Tests.Guards.HashBoundarySource L4YAML.Tests.Guards.GrammarEntryOrigin
namespace L4YAML.Tests.Guards.GrammarLayoutScheduleNative
/-- Every selected entry now proves its indentation start belongs to the original input. -/
def EntryOriginIn (i : String) (A : Warrant) (q : SurfPos) : Prop :=
  ∃ a, EntryOrigin A a q ∧ a.chars <:+ i.toList ∧ SourceEnv i A

inductive SProductive (i : String) : Warrant → Warrant → Option SurfPos → Option SurfPos → SurfPos → SurfPos → Prop where
  | ordinary {A m q r} : ValueOrdinary A q r → HashBoundary r → SProductive i A A m (some r) q r
  | nodePlain {A m o q r e} : A o → Custody o q → SNsPlainMultiLine o.floor .flowOut q r →
      SSLComments r e → OwnerFollow o.floor e → TopOrigin o q → SProductive i A A m (some r) q r
  | literal {A m o q r} : A o → Custody o q → SCLLiteral o.floor q r →
      BlockScalarEnd (SCLLiteral o.floor) o.floor q r → TopOrigin o q → SProductive i A A m none q r
  | folded {A m o q r} : A o → Custody o q → SCLFolded o.floor q r →
      BlockScalarEnd (SCLFolded o.floor) o.floor q r → TopOrigin o q → SProductive i A A m none q r
  | dash {A m q r} : EntryOriginIn i A q → Ready m q → GLit '-' q r → blankHead r.chars=true →
      SProductive i A (add A (.sequence q)) m none q r
  | question {A m q r} : EntryOriginIn i A q → Ready m q → GLit '?' q r → BlockQuestionAt r →
      SProductive i A (add A (.explicitKey q)) m none q r
  | explicitColon {A m q r} : EntryOriginIn i A q → Ready m q → GLit ':' q r → colonAt q=true → NoTabAt r → ExplicitColonLink A q →
      SProductive i A (add A (.explicitValue q)) m none q r
  | implicitPair {A m key q r ev} : EntryOriginIn i A key → Ready m key → TImplicitKey key q ev → colonAt q=true →
      Licensed A A key q → GLit ':' q r →
      SProductive i A (add A (.implicitValue key q)) m none key r
  | emptyColon {A m q r} : EntryOriginIn i A q → Ready m q → GLit ':' q r → colonAt q=true → MapOrigin A q →
      SProductive i A (add A (.emptyValue q)) m none q r

lemma schedule_suffix {A B : Warrant} {m n : Option SurfPos} {q r : SurfPos}
    (h : Schedule A B m n q r) : r.chars <:+ q.chars :=
  linear_suffix (linearize (erase h))


lemma next_scheduled {i : String} {s : ScannerState} {A B : Warrant} {m n : Option SurfPos} {q r : SurfPos}
    (h : Schedule A B m n q r) (hb : AtBoundary i s A q) (hp : NativePhase i s m)
    (hsrc : q.chars <:+ i.toList) (henv : SourceEnv i A) :
    (AtBoundary i s B r ∧ NativePhase i s n ∧ SourceEnv i B) ∨
      ∃ C D k l a b, AtBoundary i s C a ∧ NativePhase i s k ∧
        SProductive i C D k l a b ∧ a.chars <:+ i.toList ∧ SourceEnv i C ∧ Schedule D B l n b r := by
  induction h with
  | nil => exact .inl ⟨hb,hp,henv⟩
  | trivia _ he => exact .inl ⟨hb.trivia he,hp,henv⟩
  | ordinary h hbnd => exact .inr ⟨_,_,_,_,_,_,hb,hp,.ordinary h hbnd,hsrc,henv,.nil⟩
  | nodePlain ha hc hg hcom hf htop => exact .inr ⟨_,_,_,_,_,_,hb,hp,.nodePlain ha hc hg hcom hf htop,hsrc,henv,.nil⟩
  | literal ha hc hg he htop => exact .inr ⟨_,_,_,_,_,_,hb,hp,.literal ha hc hg he htop,hsrc,henv,.nil⟩
  | folded ha hc hg he htop => exact .inr ⟨_,_,_,_,_,_,hb,hp,.folded ha hc hg he htop,hsrc,henv,.nil⟩
  | dash hor hr hl hblank => exact .inr ⟨_,_,_,_,_,_,hb.trivia hor.skip,hp,.dash ⟨_,hor,hsrc,henv⟩ hr hl hblank,hor.suffix.trans hsrc,henv,.nil⟩
  | question hor hr hl hf => exact .inr ⟨_,_,_,_,_,_,hb.trivia hor.skip,hp,.question ⟨_,hor,hsrc,henv⟩ hr hl hf,hor.suffix.trans hsrc,henv,.nil⟩
  | explicitColon hor hr hl hf htab hlink => exact .inr ⟨_,_,_,_,_,_,hb.trivia hor.skip,hp,.explicitColon ⟨_,hor,hsrc,henv⟩ hr hl hf htab hlink,hor.suffix.trans hsrc,henv,.nil⟩
  | implicitPair hor hr hk hc hplan hl => exact .inr ⟨_,_,_,_,_,_,hb.trivia hor.skip,hp,.implicitPair ⟨_,hor,hsrc,henv⟩ hr hk hc hplan hl,hor.suffix.trans hsrc,henv,.nil⟩
  | emptyColon hor hr hl hf hmap => exact .inr ⟨_,_,_,_,_,_,hb.trivia hor.skip,hp,.emptyColon ⟨_,hor,hsrc,henv⟩ hr hl hf hmap,hor.suffix.trans hsrc,henv,.nil⟩
  | append hfirst ht ih1 ih2 =>
    rcases ih1 hb hp hsrc henv with ⟨hba,hpa,henva⟩|⟨C,D,k,l,a,b,hba,hpa,hprod,haSub,haEnv,hrest⟩
    · exact ih2 hba hpa ((schedule_suffix hfirst).trans hsrc) henva
    · exact .inr ⟨C,D,k,l,a,b,hba,hpa,hprod,haSub,haEnv,.append hrest ht⟩
  | release _ hr ih =>
    rcases ih hb hp hsrc henv with ⟨hba,hpa,henva⟩|⟨C,D,k,l,a,b,hba,hpa,hprod,haSub,haEnv,hrest⟩
    · exact .inl ⟨hba.release hr,hpa,henva.release hr⟩
    · exact .inr ⟨C,D,k,l,a,b,hba,hpa,hprod,haSub,haEnv,.release hrest hr⟩

lemma SProductive.source {i : String} {A B : Warrant} {m n : Option SurfPos} {q r : SurfPos}
    (h : SProductive i A B m n q r) : Productive A B q r := by
  cases h with
  | ordinary h _ => exact .ordinary h.source
  | nodePlain ha hcu h hc hf _ => exact .nodePlain ha hcu h hc hf
  | literal ha hcu h he _ => exact .literal ha hcu h he
  | folded ha hcu h he _ => exact .folded ha hcu h he
  | dash _ _ h hb => exact .dash h hb
  | question _ _ h hb => exact .question h hb
  | explicitColon _ _ h hb _ _ => exact .explicitColon h hb
  | emptyColon _ _ h hb _ => exact .emptyColon h hb
  | implicitPair _ _ hk hc hp hl => exact .implicitPair hk hc hp hl


lemma SProductive.suffix {i : String} {A B : Warrant} {m n : Option SurfPos} {q r : SurfPos}
    (h : SProductive i A B m n q r) : r.chars <:+ q.chars := by
  cases h with
  | ordinary h _ => exact ordinary_suffix h.source
  | nodePlain _ _ hg _ _ _ => exact snsPlainMultiLine_suffix hg
  | literal _ _ hg _ _ => exact sclLiteral_suffix hg
  | folded _ _ hg _ _ => exact sclFolded_suffix hg
  | dash _ _ hl _ | question _ _ hl _ | explicitColon _ _ hl _ _ _ | emptyColon _ _ hl _ _ => exact glit_suffix hl
  | implicitPair _ _ hk _ _ hl => exact (glit_suffix hl).trans (implicit_key_line hk).suffix
#print axioms next_scheduled
end L4YAML.Tests.Guards.GrammarLayoutScheduleNative
