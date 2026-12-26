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
open L4YAML.Tests.Guards.HashBoundarySource
namespace L4YAML.Tests.Guards.GrammarLayoutScheduleNative
inductive SProductive : Warrant → Warrant → Option SurfPos → Option SurfPos → SurfPos → SurfPos → Prop where
  | ordinary {A m q r} : ValueOrdinary A q r → HashBoundary r → SProductive A A m (some r) q r
  | nodePlain {A m o q r e} : A o → Custody o q → SNsPlainMultiLine o.floor .flowOut q r →
      SSLComments r e → OwnerFollow o.floor e → SProductive A A m (some r) q r
  | literal {A m o q r} : A o → Custody o q → SCLLiteral o.floor q r →
      BlockScalarEnd (SCLLiteral o.floor) o.floor q r → SProductive A A m none q r
  | folded {A m o q r} : A o → Custody o q → SCLFolded o.floor q r →
      BlockScalarEnd (SCLFolded o.floor) o.floor q r → SProductive A A m none q r
  | dash {A m q r} : Ready m q → GLit '-' q r → blankHead r.chars=true →
      SProductive A (add A (.sequence q)) m none q r
  | question {A m q r} : Ready m q → GLit '?' q r → BlockQuestionAt r →
      SProductive A (add A (.explicitKey q)) m none q r
  | explicitColon {A m q r} : Ready m q → GLit ':' q r → colonAt q=true →
      SProductive A (add A (.explicitValue q)) m none q r
  | implicitPair {A m key q r ev} : Ready m key → TImplicitKey key q ev → colonAt q=true →
      Licensed A A key q → GLit ':' q r →
      SProductive A (add A (.implicitValue key q)) m none key r
  | emptyColon {A m q r} : Ready m q → GLit ':' q r → colonAt q=true →
      SProductive A (add A (.emptyValue q)) m none q r

lemma next_scheduled {i : String} {s : ScannerState} {A B : Warrant} {m n : Option SurfPos} {q r : SurfPos}
    (h : Schedule A B m n q r) (hb : AtBoundary i s A q) (hp : NativePhase i s m) :
    (AtBoundary i s B r ∧ NativePhase i s n) ∨
      ∃ C D k l a b, AtBoundary i s C a ∧ NativePhase i s k ∧
        SProductive C D k l a b ∧ Schedule D B l n b r := by
  induction h with
  | nil => exact .inl ⟨hb,hp⟩
  | trivia _ he => exact .inl ⟨hb.trivia he,hp⟩
  | ordinary h hbnd => exact .inr ⟨_,_,_,_,_,_,hb,hp,.ordinary h hbnd,.nil⟩
  | nodePlain ha hc hg hcom hf => exact .inr ⟨_,_,_,_,_,_,hb,hp,.nodePlain ha hc hg hcom hf,.nil⟩
  | literal ha hc hg he => exact .inr ⟨_,_,_,_,_,_,hb,hp,.literal ha hc hg he,.nil⟩
  | folded ha hc hg he => exact .inr ⟨_,_,_,_,_,_,hb,hp,.folded ha hc hg he,.nil⟩
  | dash hr hl hblank => exact .inr ⟨_,_,_,_,_,_,hb,hp,.dash hr hl hblank,.nil⟩
  | question hr hl hf => exact .inr ⟨_,_,_,_,_,_,hb,hp,.question hr hl hf,.nil⟩
  | explicitColon hr hl hf => exact .inr ⟨_,_,_,_,_,_,hb,hp,.explicitColon hr hl hf,.nil⟩
  | implicitPair hr hk hc hplan hl => exact .inr ⟨_,_,_,_,_,_,hb,hp,.implicitPair hr hk hc hplan hl,.nil⟩
  | emptyColon hr hl hf => exact .inr ⟨_,_,_,_,_,_,hb,hp,.emptyColon hr hl hf,.nil⟩
  | append _ ht ih1 ih2 =>
    rcases ih1 hb hp with ⟨hba,hpa⟩|⟨C,D,k,l,a,b,hba,hpa,hprod,hrest⟩
    · exact ih2 hba hpa
    · exact .inr ⟨C,D,k,l,a,b,hba,hpa,hprod,.append hrest ht⟩
  | release _ hr ih =>
    rcases ih hb hp with ⟨hba,hpa⟩|⟨C,D,k,l,a,b,hba,hpa,hprod,hrest⟩
    · exact .inl ⟨hba.release hr,hpa⟩
    · exact .inr ⟨C,D,k,l,a,b,hba,hpa,hprod,.release hrest hr⟩

lemma schedule_suffix {A B : Warrant} {m n : Option SurfPos} {q r : SurfPos}
    (h : Schedule A B m n q r) : r.chars <:+ q.chars :=
  linear_suffix (linearize (erase h))


#print axioms next_scheduled
end L4YAML.Tests.Guards.GrammarLayoutScheduleNative
