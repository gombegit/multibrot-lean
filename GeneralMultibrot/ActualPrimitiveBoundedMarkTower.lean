/- Bounded-set preservation at every coherent actual inverse depth,
deduced solely from the literal commuting squares and properness of
the two physical maps. Not an assumed preservation of infinity.
Reconstructed proof draft; fresh kernel verification pending. -/
module
public import GeneralMultibrot.ActualPrimitiveCoherentMarkTower
public import GeneralMultibrot.ActualPrimitivePuncturedPlaneEnds
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open Function hiding extend
open GeneralMultibrot.ActualPrimitiveCoherentRootStep
open GeneralMultibrot.ActualPrimitiveCoherentMarkTower GeneralMultibrot.ActualPrimitivePuncturedPlaneEnds
namespace GeneralMultibrot.ActualPrimitiveBoundedMarkTower
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000

theorem actual_continuous_bounded (f:ℂ→ℂ)(hf:Continuous f)(X:Set ℂ):BoundedOn f X:=by
  intro R
  obtain ⟨S,hS⟩:=((isCompact_closedBall (0:ℂ) R).image hf).isBounded.exists_norm_le
  exact ⟨S,fun z hz he=>hS _ (mem_image_of_mem f (mem_closedBall_zero_iff.2 he))⟩

theorem actual_proper_reverse_bounded {f:ℂ→ℂ}(h:IsProperMap f)(R:ℝ):
    ∃S:ℝ,∀z:ℂ,‖f z‖≤R→‖z‖≤S:=by
  obtain ⟨S,hS⟩:=(h.isCompact_preimage (isCompact_closedBall (0:ℂ) R)).isBounded.exists_norm_le
  exact ⟨S,fun z hz=>hS z (mem_closedBall_zero_iff.2 hz)⟩

theorem actual_bounded_comp {f g:ℂ→ℂ}{U V:Set ℂ}(hf:BoundedOn f U)(hg:BoundedOn g V)
    (hm:MapsTo f U V):BoundedOn (g∘f) U:=by
  intro R
  obtain ⟨S,hS⟩:=hf R
  obtain ⟨T,hT⟩:=hg S
  exact ⟨T,fun z hz he=>hT _ (hm hz) (hS _ hz he)⟩

theorem actual_bounded_congr {f g:ℂ→ℂ}{U:Set ℂ}(hf:BoundedOn f U)(he:EqOn f g U):
    BoundedOn g U:=by
  intro R
  obtain ⟨S,hS⟩:=hf R
  exact ⟨S,fun z hz h=>he hz▸hS _ hz h⟩

theorem actual_extend_maps {U V:Set ℂ}(H:↥U≃ₜ↥V):MapsTo (extend H) U V:=by
  intro z hz
  rw[extend_at H hz]
  exact (H ⟨z,hz⟩).2

theorem actual_extend_inverse {U V:Set ℂ}(H:↥U≃ₜ↥V):
    EqOn (extend H.symm∘extend H) id U:=by
  intro z hz
  change extend H.symm (extend H z)=z
  rw[extend_at H hz,extend_at H.symm (H ⟨z,hz⟩).2,H.symm_apply_apply]

theorem actual_bounded_tower {d:ℕ}{P G:ℂ→ℂ}{X Y:Set ℂ}
    (hP:IsProperMap P)(hG:IsProperMap G)(T:Tower d P G X Y)
    (h0:BoundedOn (extend (T.H 0)) X)(h0':BoundedOn (extend (T.H 0).symm) Y):
    ∀n,BoundedOn (extend (T.H n)) (pre P X n)∧
      BoundedOn (extend (T.H n).symm) (pre G Y n):=by
  intro n
  induction n with
  |zero=>exact ⟨h0,h0'⟩
  |succ n ih=>
    constructor
    · intro R
      obtain ⟨S,hS⟩:=actual_continuous_bounded P hP.continuous (pre P X (n+1)) R
      obtain ⟨W,hW⟩:=ih.1 S
      obtain ⟨B,hB⟩:=actual_proper_reverse_bounded hG W
      refine ⟨B,fun z hz he=>hB _ ?_⟩
      rw[T.sq n z hz]
      exact hW _ hz (hS z hz he)
    · intro R
      obtain ⟨S,hS⟩:=actual_continuous_bounded G hG.continuous (pre G Y (n+1)) R
      obtain ⟨W,hW⟩:=ih.2 S
      obtain ⟨B,hB⟩:=actual_proper_reverse_bounded hP W
      refine ⟨B,?_⟩
      intro z hz he
      let w:=extend (T.H (n+1)).symm z
      have hw:w∈pre P X (n+1):=actual_extend_maps (T.H (n+1)).symm hz
      have hW':extend (T.H (n+1)) w=z:=actual_extend_inverse (T.H (n+1)).symm hz
      have hEq:P w=extend (T.H n).symm (G z):=by
        have h:=T.sq n w hw
        rw[hW'] at h
        rw[h]
        exact (actual_extend_inverse (T.H n) hw).symm
      apply hB
      change ‖P w‖≤W
      rw[hEq]
      exact hW _ hz (hS z hz he)

end GeneralMultibrot.ActualPrimitiveBoundedMarkTower
