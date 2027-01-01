/-
Private all-degree Multibrot AL1.1 shifted marked phase transport.
A genuine positive-phase tail is a compact homeomorphism onto the
central filled phase and preserves the unique local backward phase.
Hence its bush inverse components are globally exact compact clopen
preimages, and the earlier-hole exclusion transports without assuming
a new polynomial-like restriction of each shifted phase.
-/
module
public import GeneralMultibrot.ActualNestedBushInverse
public import GeneralMultibrot.TauCeti.Topology.Separation.InvFunOn

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualNestedBushInverse
noncomputable section
namespace GeneralMultibrot.ActualShiftedBushInverseTransport
set_option maxHeartbeats 1300000

/-- The central true relative inverse component equals the filled
phase intersected with its true full inverse; the open prefix is
automatic on every actual filled point. -/
theorem actual_central_filled_inverse_eq {d n:ℕ}(hd:2≤d){c:ℂ}
    (L:GeneralMultibrot.LittleReturnGeometry.LittleReturn d c n){B:Set ℂ}
    (hB:IsCompact B)(hBc:IsPreconnected B)
    (hBK:B⊆GeneralMultibrot.LittleReturnGeometry.littleFill L)(h0:(0:ℂ)∈B)
    (hFB:MapsTo ((GeneralMultibrot.criticalIter d c)^[n]) B B)
    (hUnique:∀w∈L.U,((GeneralMultibrot.criticalIter d c)^[n]) w=((GeneralMultibrot.criticalIter d c)^[n]) 0→w=0)(t:ℕ):
    GeneralMultibrot.ActualNestedBushInverse.relativeBush L B t=
      GeneralMultibrot.LittleReturnGeometry.littleFill L∩(((GeneralMultibrot.criticalIter d c)^[n])^[t]) ⁻¹'B:=by
  obtain ⟨hFam,_,_⟩:=actual_relative_bush_family hd L hB hBc hBK h0 hFB hUnique
  have hPrefix(j:ℕ):littleFill L⊆openReturnPrefix L j:=by
    induction j with
    | zero=>exact subset_univ _
    | succ j ih=>exact fun z hz=>⟨littleFill_subset_U L hz,ih (littleFill_return_invariant L hz)⟩
  refine subset_antisymm ?_ ?_
  · intro z hz
    exact ⟨(hFam t).2.2.2 hz,(relativeBush_eq_prefix L B t ▸ hz).2⟩
  · rintro z ⟨hz,hzB⟩
    rw [relativeBush_eq_prefix]
    exact ⟨hPrefix t hz,hzB⟩

/-- Actual local backward isolation of a compact phase under one
return implies the same under every finite iterate. -/
theorem actual_phase_backward_iterate {F:ℂ→ℂ}{C:Set ℂ}(hF:Continuous F)(hFC:MapsTo F C C)
    (hBack:∀z∈C,∀ᶠ w in 𝓝 z,F w∈C→w∈C):
    ∀t z,z∈C→∀ᶠ w in 𝓝 z,(F^[t]) w∈C→w∈C:=by
  intro t;induction t with
  | zero=>intro z hz;exact Filter.Eventually.of_forall fun w h=>h
  | succ t ih=>
    intro z hz
    filter_upwards [hBack z hz,(hF.continuousAt.tendsto.eventually (ih _ (hFC hz)))] with w hw hnext
    intro h
    exact hw (hnext (by rwa [←iterate_succ_apply]))

/-- The compact phase-relative preimage is relatively clopen in the
whole global preimage, so if connected it is the actual component. -/
theorem actual_phase_clopen_inverse_component {F:ℂ→ℂ}{C B:Set ℂ}(hF:Continuous F)
    (hC:IsCompact C)(hBC:B⊆C)(hFC:MapsTo F C C)
    (hBack:∀z∈C,∀ᶠ w in 𝓝 z,F w∈C→w∈C)
    (t:ℕ)(hA:IsPreconnected (C∩(F^[t]) ⁻¹'B)){x:ℂ}(hx:x∈C∩(F^[t]) ⁻¹'B):
    C∩(F^[t]) ⁻¹'B=connectedComponentIn ((F^[t]) ⁻¹'B) x:=by
  let S:=(F^[t]) ⁻¹'B
  let A:=C∩S
  let D:Set S:=Subtype.val ⁻¹' C
  have hDcl:IsClosed D:=hC.isClosed.preimage continuous_subtype_val
  have hDo:IsOpen D:=isOpen_iff_mem_nhds.mpr fun u hu=>by
    have huC:u.1∈C:=hu
    have hNear:=actual_phase_backward_iterate hF hFC hBack t u.1 huC
    filter_upwards [continuous_subtype_val.continuousAt.tendsto.eventually hNear] with w hw
    exact hw (hBC w.2)
  refine subset_antisymm (hA.subset_connectedComponentIn hx inter_subset_right) ?_
  rw [connectedComponentIn_eq_image hx.2]
  rintro z ⟨u,hu,rfl⟩
  exact ⟨(show IsClopen D from ⟨hDcl,hDo⟩).connectedComponent_subset (show (⟨x,hx.2⟩:S)∈D from hx.1) hu,u.2⟩

/-- Exact transport of central compact relative inverse connectedness
to the genuine shifted filled phase by its actual regular tail. -/
theorem actual_shifted_relative_inverse_connected {F G:ℂ→ℂ}{C K B B':Set ℂ}
    (hC:IsCompact C)(hGC:ContinuousOn G C)(hGI:InjOn G C)(hGK:G '' C=K)
    (hBC:B⊆C)(hBK:B'⊆K)(hGB:G '' B=B')
    (hFC:MapsTo F C C)(hFK:MapsTo F K K)(hComm:∀z∈C,G (F z)=F (G z))
    (t:ℕ)(hCentral:IsPreconnected (K∩(F^[t]) ⁻¹'B')):
    IsPreconnected (C∩(F^[t]) ⁻¹'B):=by
  let H:=invFunOn G C
  have hHK:ContinuousOn H K:=by
    rw [←hGK]
    exact hGC.continuousOn_invFunOn_image_of_isCompact hC subset_rfl hGI (by simp)
  have hGK':MapsTo G C K:=fun z hz=>hGK ▸ mem_image_of_mem G hz
  have hCommN:∀n z,z∈C→G ((F^[n]) z)=(F^[n]) (G z):=by
    intro n;induction n with
    | zero=>simp
    | succ n ih=>intro z hz;rw [iterate_succ_apply',hComm _ ((hFC.iterate n) hz),ih z hz,iterate_succ_apply']
  have hEq:C∩(F^[t]) ⁻¹'B=H '' (K∩(F^[t]) ⁻¹'B'):=by
    ext z;constructor
    · intro hz
      refine ⟨G z,⟨hGK' hz.1,?_⟩,hGI.leftInvOn_invFunOn hz.1⟩
      have hFz:(F^[t]) z∈B:=hz.2
      change (F^[t]) (G z)∈B'
      rw [←hCommN t z hz.1,←hGB]
      exact mem_image_of_mem G hFz
    · rintro ⟨u,hu,rfl⟩
      have huG:u∈G '' C:=hGK.symm ▸ hu.1
      have huHC:H u∈C:=invFunOn_mem huG
      refine ⟨huHC,?_⟩
      have he:G (H u)=u:=invFunOn_eq huG
      have hv:G ((F^[t]) (H u))∈B':=by rw [hCommN t _ huHC,he];exact hu.2
      obtain ⟨v,hvB,hv⟩:G ((F^[t]) (H u))∈G '' B:=hGB.symm ▸ hv
      have hEq:=hGI (hBC hvB) ((hFC.iterate t) huHC) hv
      change (F^[t]) (H u)∈B
      exact hEq ▸ hvB
  rw [hEq]
  exact hCentral.image H (hHK.mono inter_subset_left)

/-- Earlier excluded components meet an actual selected shifted later
component only in the earlier selected component, when all other
old bushes remain in the true invariant complement. -/
theorem actual_shifted_earlier_inverse_intersection {F:ℂ→ℂ}{C B Z:Set ℂ}
    (hFC:MapsTo F C C)(hFB:MapsTo F B B)(hBZ:B⊆Z)
    (hNo:MapsTo F (Z\B) (Z\B))(s t:ℕ):
    (C∩(F^[s+t]) ⁻¹'B)∩(F^[s]) ⁻¹'Z=C∩(F^[s]) ⁻¹'B:=by
  ext z;constructor
  · rintro ⟨⟨hzC,hzB⟩,hzZ⟩
    refine ⟨hzC,?_⟩
    by_contra hn
    have hOut:=hNo.iterate t (show (F^[s]) z∈Z\B from ⟨hzZ,hn⟩)
    exact hOut.2 (by rwa [←iterate_add_apply,Nat.add_comm])
  · intro hz
    refine ⟨⟨hz.1,?_⟩,hBZ hz.2⟩
    change (F^[s+t]) z∈B
    rw [Nat.add_comm,iterate_add_apply]
    exact hFB.iterate t hz.2

end GeneralMultibrot.ActualShiftedBushInverseTransport
