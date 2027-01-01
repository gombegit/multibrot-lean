/- Exact chart/window partition in the finite-index original
transverse label measure; recovering the chart label from its real
coordinate is injective, so no image of an arbitrary measurable map
is used. -/
module
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
@[expose] public section
noncomputable section
open Set Function MeasureTheory
namespace GeneralMultibrot.ActualALRationalStratumGlue
set_option maxHeartbeats 600000
variable {m:ℕ}{S:Set (Fin m×ℝ)}
variable (hS:MeasurableSet S)(k:S→ℕ)(hk:Measurable k)
def realStratum (v:Fin m×ℕ):Set ℝ:=
  (fun x:ℝ=>(v.1,x)) ⁻¹' (Subtype.val '' {z:S|k z=v.2})
include hS hk in
theorem realStratum_measurable(v:Fin m×ℕ):MeasurableSet (realStratum k v):=
  ((MeasurableEmbedding.subtype_coe hS).measurableSet_image.2
    (hk (measurableSet_singleton _))).preimage (measurable_const.prodMk measurable_id)
def stratumLift(v:Fin m×ℕ)(x:realStratum k v):S:=
  ⟨(v.1,x.val),by
    obtain ⟨z,_,he⟩:=x.property
    change z.val = (v.1,x.val) at he
    rw [←he]
    exact z.property⟩
theorem stratumLift_key(v:Fin m×ℕ)(x:realStratum k v):k (stratumLift k v x)=v.2:=by
  obtain ⟨z,hz,he⟩:=x.property
  have h:z=stratumLift k v x:=Subtype.ext he
  exact h ▸ hz
theorem stratumLift_measurable(v:Fin m×ℕ):Measurable (stratumLift k v):=
  (measurable_const.prodMk measurable_subtypeVal).subtype_mk
include hS in
/-- Borel class fibers on each actual real stratum assemble into a
Borel class on the original S, without modifying the event. -/
theorem actual_rational_stratum_event_glue (T:Set S)
    (hLoc:∀v:Fin m×ℕ,MeasurableSet
      (Subtype.val '' {x:realStratum k v|stratumLift k v x∈T})):
    MeasurableSet T:=by
  let E(v:Fin m×ℕ):Set (Fin m×ℝ):=
    {v.1}×ˢ(Subtype.val '' {x:realStratum k v|stratumLift k v x∈T})
  have hE(v:Fin m×ℕ):MeasurableSet (E v):=(measurableSet_singleton _).prod (hLoc v)
  have hEq:Subtype.val '' T=⋃v,E v:=by
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      let v:Fin m×ℕ:=(z.val.1,k z)
      have hR:z.val.2∈realStratum k v:=by
        exact ⟨z,rfl,Prod.eta _⟩
      let x:realStratum k v:=⟨z.val.2,hR⟩
      have hZ:stratumLift k v x=z:=Subtype.ext (Prod.eta _)
      exact mem_iUnion.2 ⟨v,rfl,⟨x,by change stratumLift k v x ∈ T; rw [hZ]; exact hz,rfl⟩⟩
    · intro h
      obtain ⟨v,hv,⟨x,hx,he⟩⟩:=mem_iUnion.1 h
      have hW:(stratumLift k v x).val=w:=Prod.ext (mem_singleton_iff.1 hv).symm he
      exact ⟨stratumLift k v x,hx,hW⟩
  exact (MeasurableEmbedding.subtype_coe hS).measurableSet_image.1
    (hEq.symm ▸ MeasurableSet.iUnion hE)
end GeneralMultibrot.ActualALRationalStratumGlue
