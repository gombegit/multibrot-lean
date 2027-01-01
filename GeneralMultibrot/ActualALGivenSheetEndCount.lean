/- Count the very SAME selected analytic trim sheets, not a
new separately chosen enumeration. Both directions of an actual
middle vertical path are counted by the physical peripheral
census on the corresponding chosen fine ordinary end. Source-only. -/
module
public import GeneralMultibrot.ActualFinePeripheralSheetCensus
public import GeneralMultibrot.CanonicalActualALCoverPinning
public import GeneralMultibrot.ActualFineRectangleEndCount
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function unitInterval
open scoped Classical
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualALCoverPinning GeneralMultibrot.ActualFinePeripheralSheetCensus
open GeneralMultibrot.ActualFineRectangleEndCount
namespace GeneralMultibrot.ActualALGivenSheetEndCount
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {X Y K Z:Set ℂ}{P Q F θ q:ℂ→ℂ}{h k:ℝ}{N:Filter ℂ}
    (A:UniversalEnd X (𝓝ˢ K) θ P h)(B:AF Y N Q k)
    (C:MarkedCoverIso P Q F h k)
    (Fm:MapsTo F X Y)(Fc:IsCoveringMap Fm.restrict)
variable {m:ℕ}(L:Fin m→ℂ→ℂ)
variable (hL:∀j,ContinuousOn (L j) Z∧MapsTo (L j) Z X∧∀z∈Z,F (L j z)=q z)
variable (hDis:Pairwise fun i j=>Disjoint (L i '' Z) (L j '' Z))
variable (hFull:(⋃j,L j '' Z)=X∩F⁻¹'(q '' Z))(hInj:InjOn q Z)

def chosenVertical (v:J→Z)(j:Fin m)(t:J):X:=
  ⟨L j (v t),(hL j).2.1 (v t).2⟩

include A B Fm Fc hDis hFull hInj

/-- Exact local degree by an actual proper target representative
and its literal trim-line parameterization. In reversed use,
v runs from the far side toward the near side; the same L
and the same physical support are retained. -/
theorem actual_given_sheet_end_count
    {J₀ J₁:Set ℝ}(α:ProperIdealPath k 0 k J₀ J₁)
    (v:J→Z)(hvc:Continuous v)(hV:∀t:J,q (v t)=Q (α.path t.1)):
    {j:Fin m|approaches (K:=K) (chosenVertical L hL v j)}.ncard=C.e.toNat:=by
  have hc(j:Fin m):Continuous (chosenVertical L hL v j):=
    (((hL j).1.comp_continuous (continuous_subtype_val.comp hvc) (fun t=>(v t).2))).subtype_mk _
  have hF(j:Fin m)(t:J):F (chosenVertical L hL v j t)=Q (α.path t.1):=
    ((hL j).2.2 (v t) (v t).2).trans (hV t)
  have hI(t:J):Injective (fun j=>chosenVertical L hL v j t):=by
    intro i j he
    by_contra hne
    exact disjoint_left.mp (hDis hne) (mem_image_of_mem _ (v t).2)
      ⟨v t,(v t).2,(congrArg Subtype.val he).symm⟩
  have hAll(t:J)(a:X)(ha:F a=Q (α.path t.1)):∃j:Fin m,chosenVertical L hL v j t=a:=by
    have hM:(a:ℂ)∈X∩F⁻¹'(q '' Z):=⟨a.2,⟨v t,(v t).2,(hV t).trans ha.symm⟩⟩
    obtain ⟨j,u,hu,he⟩:=mem_iUnion.1 (hFull.symm ▸ hM)
    have hq:q u=q (v t):=((hL j).2.2 u hu).symm.trans
      ((congrArg F he).trans (ha.trans (hV t).symm))
    exact ⟨j,Subtype.ext (by change L j (v t)=a;rw[←hInj hu (v t).2 hq];exact he)⟩
  have hR:∀z∈S k,F (P (C.R z))=Q z:=by
    intro z hz
    rw[←C.phys _ (C.Rm hz),C.TR _ hz]
  exact actual_fine_peripheral_sheet_census C.ep A B Fm Fc C.Rd C.Tm C.Rm C.RT C.TR C.phys hR
    C.per C.low C.rlow α (chosenVertical L hL v) hc hF hI hAll

theorem actual_given_sheet_local_end_budget
    {J₀ J₁:Set ℝ}(α:ProperIdealPath k 0 k J₀ J₁)
    (v:J→Z)(hvc:Continuous v)(hV:∀t:J,q (v t)=Q (α.path t.1))
    {Dmax:ℕ}(hDegree:C.e.toNat≤Dmax):
    {j:Fin m|approaches (K:=K) (chosenVertical L hL v j)}.ncard≤Dmax:=
  (actual_given_sheet_end_count A B C Fm Fc L hL hDis hFull hInj α v hvc hV).trans_le hDegree

end GeneralMultibrot.ActualALGivenSheetEndCount
