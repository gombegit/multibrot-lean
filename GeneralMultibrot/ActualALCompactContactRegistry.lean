/- Recovery reconstruction: literal finite contact-time registry of
one fixed genuine measurable rational window stratum. The compact
time slab carries the actual joint continuous analytic lift, so the
sorted times are Borel, not merely pointwise chosen. -/
module
public import GeneralMultibrot.ActualALEscapeWindowRegistry
public import GeneralMultibrot.ActualPrimitivePhysicalContactAtlas
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Classical ENNReal
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.ActualDLMaximalInitialLift
open GeneralMultibrot.RouteOrder
open GeneralMultibrot.ActualALEscapeWindowRegistry
open GeneralMultibrot.PrimitiveBorelContactCounting
namespace GeneralMultibrot.ActualALCompactContactRegistry
set_option maxHeartbeats 3000000
variable {B:ℝ}{q f:ℂ→ℂ}{D:Set ℂ}(A:MarkedInitialLift B q f D)
variable {ι:Type}(Λ:Arch ℂ ι)
def boundarySet:Set ℂ:=⋃i,Λ.isle i\Λ.intr i
theorem actual_boundarySet_closed:IsClosed (boundarySet Λ):=by
  letI:=Λ.fin
  exact isClosed_iUnion_of_finite fun i=>(Λ.closed i).sdiff (Λ.io i)
variable {l r:ℝ}{S₀:Set ℝ}
variable (hGood:∀x:S₀,∀t∈Icc l r,linePt x.val t∈A.Good)
def actualWindowEval (z:S₀×Icc l r):ℂ:=leaf A z.1.val z.2.val
include hGood in
theorem actual_window_eval_continuous:Continuous (actualWindowEval A (l:=l) (r:=r) (S₀:=S₀)):=by
  let g:S₀×Icc l r→ℂ:=fun z=>linePt z.1.val z.2.val
  have hg:Continuous g:=by unfold g linePt;fun_prop
  exact A.actual_partial_lift_open_holomorphic.2.2.1.continuousOn.comp_continuous hg
    (fun z=>hGood z.1 z.2.val z.2.property)

def relation:Set (S₀×Icc l r):=(actualWindowEval A)⁻¹'boundarySet Λ
include hGood in
theorem actual_relation_closed:IsClosed (relation A Λ (l:=l) (r:=r) (S₀:=S₀)):=
  (actual_boundarySet_closed Λ).preimage (actual_window_eval_continuous A hGood)

variable (hF:∀x:S₀,{t∈Icc l r|leaf A x.val t∈boundarySet Λ}.Finite)
include hF in
theorem actual_contact_fiber_finite (x:S₀):
    (contactFiber (relation A Λ (l:=l) (r:=r) (S₀:=S₀)) x).Finite:=by
  let times : Set ℝ := {t∈Icc l r|leaf A x.val t∈boundarySet Λ}
  have htFin : times.Finite := hF x
  let e : (Icc l r) ↪ ℝ := ⟨Subtype.val, Subtype.val_injective⟩
  have hpre : (e ⁻¹' times).Finite := Set.Finite.preimage_embedding e htFin
  refine hpre.subset ?_
  intro t ht
  change t.val∈times
  change t.val∈Icc l r ∧ leaf A x.val t.val∈boundarySet Λ
  have hc : leaf A x.val t.val∈boundarySet Λ := ht
  exact ⟨t.property,hc⟩

def contactCount (x:S₀):ℕ:=
  (contactHeights (relation A Λ) (Subtype.val:Icc l r→ℝ) (actual_contact_fiber_finite A Λ hF) x).card
def contactAt (k:ℕ)(default:ℝ)(x:S₀):ℝ:=
  contactTime (relation A Λ) (Subtype.val:Icc l r→ℝ)
    (actual_contact_fiber_finite A Λ hF) k default x

include hGood in
theorem actual_contactAt_measurable(k:ℕ)(default:ℝ):
    Measurable (contactAt A Λ hF k default):=by
  letI:CompactSpace (Icc l r):=isCompact_iff_compactSpace.mp isCompact_Icc
  exact actual_contact_time_measurable (relation A Λ) (Subtype.val:Icc l r→ℝ)
    (actual_contact_fiber_finite A Λ hF) (actual_relation_closed A Λ hGood)
    continuous_subtype_val Subtype.val_injective k default

include hGood in
theorem actual_contactCount_measurable:Measurable (contactCount A Λ hF):=by
  letI:CompactSpace (Icc l r):=isCompact_iff_compactSpace.mp isCompact_Icc
  have hE(x:S₀):(contactCount A Λ hF x:ℕ∞)=(contactFiber (relation A Λ (l:=l) (r:=r) (S₀:=S₀)) x).encard:=by
    let C : Set (Icc l r) := contactFiber (relation A Λ (l:=l) (r:=r) (S₀:=S₀)) x
    let hf : C.Finite := actual_contact_fiber_finite A Λ hF x
    let u : Icc l r→ℝ := Subtype.val
    have hu : Injective u := Subtype.val_injective
    change ((hf.toFinset.image u).card:ℕ∞)=C.encard
    rw [Finset.card_image_of_injective _ hu, hf.encard_eq_coe_toFinset_card]
  apply measurable_to_countable'
  intro n
  have he:contactCount A Λ hF ⁻¹'{n}=
      {x|(n:ℕ∞)≤(contactFiber (relation A Λ (l:=l) (r:=r) (S₀:=S₀)) x).encard}\
      {x|((n+1:ℕ):ℕ∞)≤(contactFiber (relation A Λ (l:=l) (r:=r) (S₀:=S₀)) x).encard}:=by
    ext x
    change contactCount A Λ hF x=n ↔
      (n:ℕ∞)≤(contactFiber (relation A Λ (l:=l) (r:=r) (S₀:=S₀)) x).encard ∧
        ¬((n+1:ℕ):ℕ∞)≤(contactFiber (relation A Λ (l:=l) (r:=r) (S₀:=S₀)) x).encard
    rw [←hE x]
    simp only [ENat.natCast_le_natCast]
    omega
  rw[he]
  exact (contact_count_measurable (relation A Λ (l:=l) (r:=r) (S₀:=S₀)) (actual_relation_closed A Λ hGood) n).diff
    (contact_count_measurable (relation A Λ (l:=l) (r:=r) (S₀:=S₀)) (actual_relation_closed A Λ hGood) (n+1))

theorem actual_contactAt_increasing (x:S₀){i j:ℕ}(hij:i<j)(hj:j<contactCount A Λ hF x):
    contactAt A Λ hF i l x<contactAt A Λ hF j l x:=by
  change j<(contactHeights (relation A Λ (l:=l) (r:=r) (S₀:=S₀))
    (Subtype.val:Icc l r→ℝ) (actual_contact_fiber_finite A Λ hF) x).card at hj
  unfold contactAt contactTime
  rw[dif_pos (hij.trans hj),dif_pos hj]
  exact (Finset.orderEmbOfFin _ rfl).strictMono hij

theorem actual_contactAt_exact (x:S₀){i:ℕ}(hi:i<contactCount A Λ hF x):
    contactAt A Λ hF i l x∈Icc l r∧
      leaf A x.val (contactAt A Λ hF i l x)∈boundarySet Λ:=by
  change i<(contactHeights (relation A Λ (l:=l) (r:=r) (S₀:=S₀))
    (Subtype.val:Icc l r→ℝ) (actual_contact_fiber_finite A Λ hF) x).card at hi
  unfold contactAt contactTime
  rw[dif_pos hi]
  let F:=contactHeights (relation A Λ (l:=l) (r:=r) (S₀:=S₀)) (Subtype.val:Icc l r→ℝ) (actual_contact_fiber_finite A Λ hF) x
  have h:((F.orderEmbOfFin rfl ⟨i,hi⟩):ℝ)∈F:=by
    exact Finset.orderEmbOfFin_mem _ _ _
  have h' : ((F.orderEmbOfFin rfl ⟨i,hi⟩):ℝ)∈
      (actual_contact_fiber_finite A Λ hF x).toFinset.image (Subtype.val:Icc l r→ℝ) := h
  obtain ⟨t,ht,he⟩:=Finset.mem_image.1 h' 
  have hT:t∈contactFiber (relation A Λ (l:=l) (r:=r) (S₀:=S₀)) x:=(actual_contact_fiber_finite A Λ hF x).mem_toFinset.1 ht
  exact he ▸ ⟨t.property,hT⟩
end GeneralMultibrot.ActualALCompactContactRegistry
