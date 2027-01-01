/- AL6.5 actual gate lift. A continuous full real upper boundary
parameter with EXACT integer fibers is a circle cover. Any
physical connecting boundary path within one actual gate lifts
with one true integer offset; the full real interval between the
lift endpoints projects into that gate, without assuming any
orientation of the local annular chart. -/
module
public import GeneralMultibrot.ActualAnnularOrderedGateCuts
public import GeneralMultibrot.TauCeti.Topology.Instances.AddCircle.LiftIco
public import Mathlib.Topology.Covering.AddCircle

@[expose] public section
open Set Filter Topology Function Complex unitInterval
noncomputable section
namespace GeneralMultibrot.ActualALGateBoundaryLift
set_option maxHeartbeats 2200000

theorem actual_boundary_integer_circle_eq {Q:ℝ→ℂ}
    (hFib:∀s t:ℝ,Q s=Q t↔∃n:ℤ,t=s+n)(s t:ℝ):
    Q s=Q t↔(s:AddCircle (1:ℝ))=(t:AddCircle (1:ℝ)):=by
  constructor
  · intro he
    obtain ⟨j,hj⟩:=(hFib s t).1 he
    have hh:((t-s:ℝ):AddCircle (1:ℝ))=0:=(AddCircle.coe_eq_zero_iff (1:ℝ)).mpr
      ⟨j,by rw [zsmul_eq_mul,mul_one];linarith⟩
    rw [AddCircle.coe_sub,sub_eq_zero] at hh
    exact hh.symm
  · intro he
    have hh:((t-s:ℝ):AddCircle (1:ℝ))=0:=by rw [AddCircle.coe_sub,he,sub_self]
    obtain ⟨j,hj⟩:=(AddCircle.coe_eq_zero_iff (1:ℝ)).mp hh
    rw [zsmul_eq_mul,mul_one] at hj
    exact (hFib s t).2 ⟨j,by linarith⟩

/-- Exact physical invariant real interval in the chosen gate. -/
theorem actual_boundary_gate_path_lift {Q:ℝ→ℂ}
    (hQc:Continuous Q)(hFib:∀s t:ℝ,Q s=Q t↔∃n:ℤ,t=s+n)
    {G:Set ℂ}{a b:ℝ}(γ:Path (Q a) (Q b))(hγ:∀t:I,γ t∈G)(hGR:G⊆range Q):
    ∃n:ℤ,Q '' uIcc a (b+n)⊆G:=by
  let f:AddCircle (1:ℝ)→ℂ:=AddCircle.liftIco 1 0 Q
  have h01:Q 0=Q (0+1):=(hFib 0 (0+1)).2 ⟨1,by simp⟩
  have hc:Continuous f:=AddCircle.liftIco_continuous h01 hQc.continuousOn
  have hcQ(x:ℝ):f (x:AddCircle (1:ℝ))=Q x:=by
    let u:=AddCircle.equivIco (1:ℝ) 0 (x:AddCircle (1:ℝ))
    have he:((u:ℝ):AddCircle (1:ℝ))=(x:AddCircle (1:ℝ)):=AddCircle.coe_equivIco
    rw [←he]
    change AddCircle.liftIco (1:ℝ) 0 Q (u:ℝ)=Q x
    rw [AddCircle.liftIco_coe_apply u.property]
    exact (actual_boundary_integer_circle_eq hFib _ _).mpr he
  have hSurj:Surjective (fun x:ℝ=>(x:AddCircle (1:ℝ))):=by
    intro x
    exact ⟨(AddCircle.equivIco (1:ℝ) 0 x).val,AddCircle.coe_equivIco⟩
  have hf:∀x,f x∈range Q:=by intro x;obtain ⟨v,rfl⟩:=hSurj x;exact ⟨v,(hcQ v).symm⟩
  let ff:AddCircle (1:ℝ)→ ↥(range Q):=fun x=>⟨f x,hf x⟩
  have hff:Bijective ff:=by
    constructor
    · intro x y he
      obtain ⟨s,rfl⟩:=hSurj x
      obtain ⟨t,rfl⟩:=hSurj y
      apply (actual_boundary_integer_circle_eq hFib _ _).mp
      exact (hcQ s).symm.trans ((congrArg Subtype.val he).trans (hcQ t))
    · rintro ⟨_,x,rfl⟩
      exact ⟨(x:AddCircle (1:ℝ)),Subtype.ext (hcQ x)⟩
  let E: AddCircle (1:ℝ)≃ₜ ↥(range Q):=(Equiv.ofBijective ff hff).toHomeomorphOfContinuousClosed
    (hc.subtype_mk _) (hc.subtype_mk _).isClosedMap
  let g:C(I,AddCircle (1:ℝ)):=⟨fun v=>E.symm ⟨γ v,hGR (hγ v)⟩,
    E.symm.continuous.comp (γ.continuous.subtype_mk _)⟩
  have h0:(a:AddCircle (1:ℝ))=g 0:=by
    apply E.injective
    rw [show E (g 0)=⟨γ 0,hGR (hγ 0)⟩ from E.apply_symm_apply _]
    exact Subtype.ext ((hcQ a).trans γ.source.symm)
  haveI:ContractibleSpace I:=(convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by norm_num⟩
  haveI:LocallyPathConnectedSpace I:=(convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  obtain ⟨L,⟨hL0,hL⟩,-⟩:=(AddCircle.isCoveringMap_coe (1:ℝ)).existsUnique_continuousMap_lifts
    g 0 a h0
  have hQ(t:I):Q (L t)=γ t:=by
    have he:=congrArg (fun x:AddCircle (1:ℝ)=>(E x:ℂ)) (congrFun hL t)
    exact (hcQ _).symm.trans (he.trans (congrArg Subtype.val (E.apply_symm_apply ⟨γ t,hGR (hγ t)⟩)))
  obtain ⟨n,hn⟩:=(hFib b (L 1)).1 (γ.target.symm.trans (hQ 1).symm)
  refine ⟨n,?_⟩
  have hCon:IsPreconnected (range L):=isPreconnected_range L.continuous
  have ha:a∈range L:=⟨0,hL0⟩
  have hb:b+n∈range L:=⟨1,hn⟩
  rintro z ⟨w,hw,rfl⟩
  have hw':w∈range L:=hCon.ordConnected.uIcc_subset ha hb hw
  obtain ⟨v,rfl⟩:=hw'
  exact (hQ v).symm ▸ hγ v

end GeneralMultibrot.ActualALGateBoundaryLift
