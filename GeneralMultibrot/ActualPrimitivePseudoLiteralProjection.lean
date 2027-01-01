/- Actual corrected source class labels and local degree count, on literal measured source domain transported through one exact set equality. -/
module
public import GeneralMultibrot.ActualPrimitiveGapProjectionChain
public import GeneralMultibrot.ActualPrimitivePseudoFineProjectionMarks
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveSourceSegmentClasses GeneralMultibrot.ActualPrimitivePseudoProperLiftClasses
open GeneralMultibrot.ActualPrimitiveProjectedSegmentClasses GeneralMultibrot.ActualPrimitiveProjectedGapExclusion
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph GeneralMultibrot.ActualPrimitiveTrimmedMarking
open GeneralMultibrot.ActualPrimitivePseudoFineProjectionMarks GeneralMultibrot.ActualPrimitiveSegDomainTransport
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedTower.PseudoMarked
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.ActualPrimitivePseudoBaseMonodromy
open GeneralMultibrot.ActualPrimitivePseudoRegularCover GeneralMultibrot.ActualPrimitiveCycleIndex
open GeneralMultibrot.PrimitiveQuantitative
namespace GeneralMultibrot.ActualPrimitivePseudoLiteralProjection
set_option autoImplicit false
set_option maxHeartbeats 3800000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{M M':PseudoMarked d p c φ}(hd:2≤d)
variable {U:Set ℂ}{K:Fin p→Set ℂ}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
local notation "N₀"=>τ*p
local notation "F₀"=>(criticalIter d c∘φ)^[N₀]
local notation "Y₀"=>physicalDomain U K
variable (H:Sys (physicalDomain U K) (physicalF U K) P h)(L:LowSystem H)
    (Ex:EndExhaustion (U:=U) (K:=K) P h)
variable (r:Option (Fin p)→ℝ)(hr:∀e,0≤r e∧r e<L.k e/2)
    (hrPos:∀i:Fin p,0<r (some i))
variable {E:trimmed H L (fun _=>0)≃ₜtrimmed H L r}
    (hEi:∀x,(E.symm x:ℂ)=radialMap H L r (fun e=>radialPull (r e) (L.k e/2)) x)
variable (hV:trimmed H L r=U\⋃i:ZMod p,closure (M.B i))
    (hFr:∀i:ZMod p,frontier (M.B i)=(fun x:ℝ=>P (some (phase i)) ((x:ℂ)+(r (some (phase i)):ℂ)*I)) '' Icc 0 1)
variable {q₀:ℕ}(e:Fin q₀≃M.level (τ*p))
variable {Ps:Option (Fin q₀)→ℂ→ℂ}{hs:Option (Fin q₀)→ℝ}
local notation "X₀"=>physicalDomain (F₀ ⁻¹' U) (fun i:Fin q₀=>closure (Subtype.val (e i)))
local notation "X₁"=>pseudoSource (d:=d) (c:=c) (φ:=φ) (n:=(τ*p)) (trimmed H L r)
variable (Hs:Sys (physicalDomain (((criticalIter d c∘φ)^[τ*p]) ⁻¹' U) (fun i:Fin q₀=>closure (e i).val))
    (physicalF (((criticalIter d c∘φ)^[τ*p]) ⁻¹' U) (fun i:Fin q₀=>closure (e i).val)) Ps hs)
variable (Ls:LowSystem Hs)
variable (he:physicalDomain (((criticalIter d c∘φ)^[τ*p]) ⁻¹' U) (fun i:Fin q₀=>closure (e i).val)=
    pseudoSource (d:=d) (c:=c) (φ:=φ) (n:=(τ*p)) (trimmed H L r))
variable {κ w Wout Cerr:ℝ}(A:Arcs p κ w Wout Cerr)(b:A.Arc→Arc P h)
variable (hneq:∀α β,α≠β→¬(b α).Eqv (b β))(hY:IsOpen (physicalDomain U K))
variable (hb0:∀α,(b α).e=some (phase (A.asrc α)))(hb1:∀α,(b α).f=some (phase (A.atgt α)))
variable {β₀:NoWanderingDomains.BeltramiCoeff}(hQC:NoWanderingDomains.IsQCAnalytic φ β₀)(hSub:∀i:ZMod p,closure (M.B i)⊆M'.B i)
    (hNon:∀i,(M.K i).Nontrivial)
    (hVreg:trimmed H L r⊆(actualPseudoValues (criticalIter d c∘φ) (τ*p))ᶜ)
    (hCompact:∀C:Set (physicalDomain U K),IsCompact C→∀j,(Subtype.val '' C)ᶜ∈physicalF U K j)
    (hLowOld:∀i:ZMod p,P (some (phase i)) '' S (L.k (some (phase i)))⊆M'.B i)
    (hE:∀x,(E x:ℂ)=radialMap H L (fun _=>0) (fun e=>radialPush (r e) (L.k e/2)) x)

/-- Literal labels of the corrected source Seg class, same physical component index. -/
def sourceOf (s:Seg Hs Ls):M.level N₀:=e (src Hs Ls s)
def targetOf (s:Seg Hs Ls):Option (M.level N₀):=(tgt Hs Ls s).map e

/-- The actual map of the literal source quotient is the proper polynomial
projection followed by the actual radial trim inverse. -/
def literalMap : X₀→Y₀:=
  pseudo_q H L r (E:=E) (d:=d) (c:=c) (φ:=φ) (τ:=τ) hd ∘ Homeomorph.setCongr he

theorem literalMap_proper : IsProperMap (literalMap hd H L r (E:=E) e he):=
  (pseudo_q_proper H L r (E:=E) (d:=d) (c:=c) (φ:=φ) (τ:=τ) hd).comp (Homeomorph.setCongr he).isProperMap

def literalProj : Seg Hs Ls→Option A.Arc:=
  proj Hs Ls H L (literalMap hd H L r (E:=E) e he) (literalMap_proper hd H L r (E:=E) e he) b hneq hY

theorem literal_proj_cast (s:Seg Hs Ls):literalProj hd H L r (E:=E) e Hs Ls he A b hneq hY s=
    proj (sysCast he Hs) (lowCast he Hs Ls) H L (pseudo_q H L r (E:=E) (d:=d) (c:=c) (φ:=φ) (τ:=τ) hd)
      (pseudo_q_proper H L r (E:=E) (d:=d) (c:=c) (φ:=φ) (τ:=τ) hd) b hneq hY (segCast he Hs Ls s):=
  cast_proj he Hs Ls H L b hneq hY (literalMap hd H L r (E:=E) e he)
    (pseudo_q H L r (E:=E) (d:=d) (c:=c) (φ:=φ) (τ:=τ) hd) (literalMap_proper hd H L r (E:=E) e he)
    (pseudo_q_proper H L r (E:=E) (d:=d) (c:=c) (φ:=φ) (τ:=τ) hd) (fun _=>rfl) s

include hr hrPos hEi hV hFr Ex hb0 hb1 in
/-- Exact actual current inverse component labels for every selected Seg. -/
theorem actual_literal_projection_marks (s:Seg Hs Ls)(α:A.Arc)
    (hSel:literalProj hd H L r (E:=E) e Hs Ls he A b hneq hY s=some α):
    A.asrc α=ov (sourceOf e Hs Ls s)∧∃J,targetOf e Hs Ls s=some J∧ov J=A.atgt α:=by
  have hSel':proj (sysCast he Hs) (lowCast he Hs Ls) H L (pseudo_q H L r (E:=E) (d:=d) (c:=c) (φ:=φ) (τ:=τ) hd)
      (pseudo_q_proper H L r (E:=E) (d:=d) (c:=c) (φ:=φ) (τ:=τ) hd) b hneq hY (segCast he Hs Ls s)=some α:=
    (literal_proj_cast hd H L r (E:=E) e Hs Ls he A b hneq hY s).symm.trans hSel
  have hMarks:=actual_fine_quotient_marks hd H L Ex r hr hrPos hEi hV hFr e (sysCast he Hs) (lowCast he Hs Ls) b hneq hY _ α hSel'
  change (b α).e=some (label e (src (sysCast he Hs) (lowCast he Hs Ls) (segCast he Hs Ls s)))∧
    (b α).f=(tgt (sysCast he Hs) (lowCast he Hs Ls) (segCast he Hs Ls s)).map (label e) at hMarks
  rw [cast_src he Hs Ls s,cast_tgt he Hs Ls s] at hMarks
  refine ⟨?_,?_⟩
  · exact (ZMod.finEquiv p).symm.injective (Option.some.inj ((hb0 α).symm.trans hMarks.1))
  · cases ht:tgt Hs Ls s with
    | none=>rw [ht,Option.map_none,hb1 α] at hMarks;cases hMarks.2
    | some j=>
      refine ⟨e j,?_,?_⟩
      · simp [targetOf,ht]
      · rw [ht,hb1 α] at hMarks
        exact (ZMod.finEquiv p).symm.injective (Option.some.inj hMarks.2).symm

include hQC hr hrPos hEi hV hFr Ex hSub hNon hVreg hCompact hLowOld hE in
/-- Exact lift count from the literal full regular preimage, with no
independent assumption of multiplicity or orbit incidence. -/
theorem actual_literal_projection_card (W:M.level (τ*p))(α:A.Arc):
    {s:Seg Hs Ls|sourceOf e Hs Ls s=W∧literalProj hd H L r (E:=E) e Hs Ls he A b hneq hY s=some α}.encard≤
      (M.actualTower hd).deg d (τ*p) W:=by
  let j:=e.symm W
  have hj:e j=W:=e.apply_symm_apply W
  have hSet:{s:Seg Hs Ls|sourceOf e Hs Ls s=W∧literalProj hd H L r (E:=E) e Hs Ls he A b hneq hY s=some α}=
      {s:Seg Hs Ls|src Hs Ls s=j∧proj Hs Ls H L (literalMap hd H L r (E:=E) e he)
        (literalMap_proper hd H L r (E:=E) e he) b hneq hY s=some α}:=by
    ext s
    change (e (src Hs Ls s)=W∧_)↔(src Hs Ls s=j∧_)
    rw [←hj,e.injective.eq_iff]
    rfl
  rw [hSet,cast_selected_encard he Hs Ls H L b hneq hY (literalMap hd H L r (E:=E) e he)
      (pseudo_q H L r (E:=E) (d:=d) (c:=c) (φ:=φ) (τ:=τ) hd) (literalMap_proper hd H L r (E:=E) e he)
      (pseudo_q_proper H L r (E:=E) (d:=d) (c:=c) (φ:=φ) (τ:=τ) hd) (fun _=>rfl) j α,←hj]
  exact actual_fine_quotient_lift_card hd H L Ex r hr hrPos hEi hV hFr e (sysCast he Hs) (lowCast he Hs Ls) b hneq hY
    hQC hSub hNon hVreg hCompact hLowOld hE j α

end GeneralMultibrot.ActualPrimitivePseudoLiteralProjection
