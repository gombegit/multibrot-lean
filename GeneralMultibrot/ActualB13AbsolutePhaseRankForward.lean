/- Exact absolute-phase transport of an actual raw rank lift.
The inverse factor is pinned at the true physical dividing anchor;
the resulting rank coordinates maintain the uniform deck bound
independently of absolute period. This does not yet identify two
different continued lifts merely from equal physical landing
points. Reconstructed unverified draft. -/
module
public import GeneralMultibrot.ActualBasedInverseFactor
public import GeneralMultibrot.ActualBasedDeckTurnBound
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1800000
local notation "𝔻" => ball (0:ℂ) 1

theorem actual_absolute_phase_rank_inverse_forward
    {f R₀ Ri I G K:ℂ→ℂ}{p i q:ℕ}(hi:i≤p)(hq:0 < q)
    (hf:Differentiable ℂ f)(hR₀:DifferentiableOn ℂ R₀ 𝔻)
    (hReg:∀z∈𝔻,deriv R₀ z≠0)
    (hId:DifferentiableOn ℂ I 𝔻)(hIm:MapsTo I 𝔻 𝔻)(hI0:I 0=0)
    (hGd:DifferentiableOn ℂ G 𝔻)(hGm:MapsTo G 𝔻 𝔻)(hG0:G 0=0)
    (hKd:DifferentiableOn ℂ K 𝔻)(hKm:MapsTo K 𝔻 𝔻)(hK0:K 0=0)
    (hI:∀z∈𝔻,f^[p] (R₀ (I z))=R₀ z)
    (hG:∀z∈𝔻,f^[p-i] (Ri (G z))=R₀ z)
    (hK:∀z∈𝔻,f^[i] (R₀ (K z))=Ri z):
    let F:=G∘(I^[q-1])
    DifferentiableOn ℂ F 𝔻∧MapsTo F 𝔻 𝔻∧F 0=0∧
    ∀z∈𝔻,Ri (F z)=f^[i] (R₀ ((I^[q]) z)):=by
  intro F
  have hp:i+(p-i)=p:=by omega
  have hFac:=actual_based_inverse_factor (f:=f) (R₀:=R₀) (Rmid:=Ri) (R₁:=R₀) (I:=I) (J:=G) (K:=K) (a:=i) (b:=p-i) hf hR₀ hR₀ hReg hId hIm hI0
    hGd hGm hG0 hKd hKm hK0 (by rw[hp];exact hI) hG hK
  have H:=actual_physical_inverse_iterate (F:=f^[p]) (R:=R₀) hId hIm hI0 hI (q-1)
  refine ⟨hGd.comp H.1 H.2.1,hGm.comp H.2.1,?_,?_⟩
  · change G ((I^[q-1]) 0)=0
    rw[H.2.2.1,hG0]
  · intro z hz
    have hQ:(I^[q-1]) z∈𝔻:=H.2.1 hz
    have hE:=hFac hQ
    change Ri (G ((I^[q-1]) z))=f^[i] (R₀ ((I^[q]) z))
    have hIter : (I^[q]) z=I ((I^[q-1]) z) := by
      conv_lhs => rw [show q=(q-1)+1 by omega,iterate_succ_apply']
    rw[hIter,hE]
    exact (hK _ (hGm hQ)).symm

theorem actual_absolute_phase_rank_near {P Q:ℂ→ℂ}{h m C:ℝ}
    (hm:0 < m)(hmh:m≤h)(L:ActualLiftedEnd P Q h)
    {w:ℂ}(hw:w∈S h)(hwi:w.im=h/2)(hNear:dd 0 (L.T' w)≤C)
    {G:ℂ→ℂ}(hGd:DifferentiableOn ℂ G 𝔻)(hGm:MapsTo G 𝔻 𝔻)(hG0:G 0=0)
    {d:ℕ}{j:ℤ}(hj:|(j:ℝ)|≤d):
    G (L.T' (L.T 0+j))∈𝔻∧dd 0 (G (L.T' (L.T 0+j)))≤2*C+π*(d:ℝ)/m:=by
  refine ⟨hGm (L.maps' (add_mem (L.maps (by simp)) j)),?_⟩
  exact (actual_based_deck_inverse_shift_bound hm hmh L hw hwi hNear hGd hGm hG0 j).trans (by gcongr)

end GeneralMultibrot.ActualNormalizedFilledEnd
