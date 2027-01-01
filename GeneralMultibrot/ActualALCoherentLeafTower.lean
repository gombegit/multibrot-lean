/- Arbitrary-depth coherent actual marked initial branches for one
specific canonical rectangle, including its real horizontal labels.
Every continued deepest leaf projects to the same earlier literal
leaf, not a new path in the same homotopy class.
Recovery source pending kernel check. -/
module
public import GeneralMultibrot.ActualALMarkedInitialTimeTransfer
public import GeneralMultibrot.ActualNestedTimePieceGapTransport

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.ActualDLMaximalInitialLift GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualNestedTimePieceGapTransport GeneralMultibrot.ActualFilledReturnCommutation
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2400000
variable {d base:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
  {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
  {A₀:FilledEnd (G.Y V 0) (G.K 0)}(C:CoherentTimeTower G V A₀)
  (X:ℝ)(q:ℂ→ℂ)(F:Set ℂ)

theorem CoherentTimeTower.incAt_self (r:ℕ):
    EqOn (C.incAt r r le_rfl).G id (C.A r).D:=by
  let A:=C.A r
  let J:=C.incAt r r le_rfl
  have hz:A.H 0∈A.C:=A.HC ▸ mem_image_of_mem _ (G.zero_mem r)
  exact actual_filled_lift_eq A.Dsimply.isPathConnected.isConnected.isPreconnected
    A.Dopen A.Qdiff A.Qregular J.diff.continuousOn continuousOn_id J.maps
    (fun z hz=>J.rel z hz) (A.CD hz) (J.phys 0 (J.KO (G.zero_mem r)))

structure CoherentLeafTower where
  L:(t:ℕ)→MarkedInitialLift X q (C.incAt 0 t (Nat.zero_le t)).G (C.A t).D
  seed:∀t,(L t).seed=(invFunOn (C.incAt 0 t (Nat.zero_le t)).G
    ((C.A t).H '' (C.incAt 0 t (Nat.zero_le t)).O))∘q
  low:∀t x,x∈Ioo 0 X→∃η>0,∃s∈Ioo (0:ℝ) 1,
    ∀x'∈ball x η,∀u∈Ioc 0 s,linePt x' u∈(L t).L
  start:∀t x,x∈Ioo 0 X→∀O∈𝓝ˢ ((C.A t).H '' F),∀ᶠ u:ℝ in 𝓝[>] 0,
    linePt x u∈(L t).Good∧(L t).endpoint (linePt x u)∈O
  earlierGood:∀r l,r≤l→(L l).Good⊆(L r).Good
  earlierEndpoint:∀r l (hr:r≤l),EqOn ((C.incAt r l hr).G∘(L l).endpoint) (L r).endpoint (L l).Good

theorem actual_AL_coherent_leaf_tower (hF:F⊆G.K 0)(qd:DifferentiableOn ℂ q (Bx X))
    (hLo:∀x∈Ioo 0 X,∀O∈𝓝ˢ ((C.A 0).H '' F),q⁻¹'O∈𝓝[Bx X] (x:ℂ))
    (hStart:∀x∈Ioo 0 X,∀O∈𝓝ˢ ((C.A 0).H '' F),∀ᶠ t:ℝ in 𝓝[>] 0,q (linePt x t)∈O):
    Nonempty (CoherentLeafTower C X q F):=by
  classical
  have hL(t:ℕ):=actual_AL_initial_lift_same_collar (C.A t) (C.A 0) (C.incAt 0 t (Nat.zero_le t)) hF qd hLo hStart
  let L:=fun t=>Classical.choose (hL t)
  have hSeed(t:ℕ):=(Classical.choose_spec (hL t)).2.1
  have hLow(t:ℕ):=(Classical.choose_spec (hL t)).2.2.1
  have hStart'(t:ℕ):=(Classical.choose_spec (hL t)).2.2.2
  have hEarlier(r l:ℕ)(hr:r≤l):=
    actual_AL_initial_lift_time_transfer (C.A 0) (C.A r) (C.A l)
      (C.incAt 0 r (Nat.zero_le r)) (C.incAt 0 l (Nat.zero_le l)) (C.incAt r l hr)
      (L r) (L l) (C.incAt_comp (Nat.zero_le r) hr) (hLow r) (hLow l)
      (actual_AL_coherent_low_seeds (C.A 0) (C.A r) (C.A l)
        (C.incAt 0 r (Nat.zero_le r)) (C.incAt 0 l (Nat.zero_le l)) (C.incAt r l hr)
        (G.nested_caps (Nat.zero_le r)) hF (L r) (L l) (hSeed r) (hSeed l) hStart)
  exact ⟨⟨L,hSeed,hLow,hStart',fun r l hr=>(hEarlier r l hr).1,fun r l hr=>(hEarlier r l hr).2⟩⟩

variable {X q F}

/-- Source base time is exactly the given literal original rectangle.
This uses the genuine self-inclusion identity. -/
theorem CoherentLeafTower.base_endpoint (L:CoherentLeafTower C X q F){z:ℂ}
    (hz:z∈(L.L 0).Good):(L.L 0).endpoint z=q z:=by
  obtain ⟨hD,hE⟩:=(L.L 0).endpoint_maps_eq hz
  rw [C.incAt_self 0 hD] at hE
  exact hE

/-- Exact full source path at every earlier time. The endpoint
inclusion is retained at all parameters, including both endpoints.
No claim of terminal landing is made from positive-time Good alone. -/
theorem CoherentLeafTower.earlier_completed_path
    (L:CoherentLeafTower C X q F){r l:ℕ}(hr:r≤l){x:ℝ}
    (γ:C(I,ℂ))(hγ:∀t,γ t∈(C.A l).D)
    (hGood:∀t∈Ioo (0:ℝ) 1,linePt x t∈(L.L l).Good)
    (hExact:∀t∈Ioo (0:I) 1,γ t=(L.L l).endpoint (linePt x (t:ℝ))):
    ∃δ:C(I,ℂ),(∀t,δ t∈(C.A r).D)∧
      (∀t,δ t=(C.incAt r l hr).G (γ t))∧
      (∀t∈Ioo (0:I) 1,δ t=(L.L r).endpoint (linePt x (t:ℝ)))∧
      ∀B⊆G.K r,γ⁻¹'((C.A l).H '' B)=δ⁻¹'((C.A r).H '' B):=by
  let J:=C.incAt r l hr
  let δ:=actual_nested_path (C.A l) (C.A r) J γ hγ
  refine ⟨δ,fun t=>J.maps (hγ t),fun _=>rfl,?_,?_⟩
  · intro t ht
    change J.G (γ t)=_
    rw [hExact t ht]
    exact L.earlierEndpoint r l hr (hGood _ ⟨ht.1,ht.2⟩)
  · intro B hB
    exact actual_nested_contact_times (C.A l) (C.A r) J B hB γ hγ

end GeneralMultibrot.ActualALMeasuredSelection
