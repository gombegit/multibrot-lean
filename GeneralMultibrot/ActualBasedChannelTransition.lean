/- Literal bounded displacement of the shifted first inverse
transition in the genuine d-way marked-petal cycle. Only the
physical deck input is changed; degree and projection stay exact. -/
module
public import GeneralMultibrot.ActualBasedDeckTurnBound
public import GeneralMultibrot.ActualPetalCycleTransition
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1600000

/-- An actual integer turn is induced by an honest disk automorphism
on the chosen lifted peripheral end. -/
theorem actual_based_end_deck_shift {Y:Set ℂ}{p P:ℂ→ℂ}{h m C:ℝ}{N:Filter ℂ}
    (E:AF Y N P h)(L:ActualLiftedEnd p P h)
    (hm:0<m)(hmh:m≤h){w:ℂ}(hw:w∈S h)(hwi:w.im=h/2)(hNear:dd 0 (L.T' w)≤C)
    (j:ℤ):
    ∃D:ℂ→ℂ,DifferentiableOn ℂ D (ball 0 1)∧MapsTo D (ball 0 1) (ball 0 1)∧
      (∀u∈ball (0:ℂ) 1,p (D u)=p u)∧
      (∀z∈S h,D (L.T' z)=L.T' (z+j))∧
      dd 0 (D 0)≤2*C+π*|(j:ℝ)|/m:=by
  let D:=fun z=>L.T' (L.T z+j)
  have hmS:MapsTo (fun z:ℂ=>L.T z+j) (ball 0 1) (S h):=fun z hz=>add_mem (L.maps hz) j
  refine ⟨D,L.diff'.comp (L.diff.add_const _) hmS,L.maps'.comp hmS,?_,?_,?_⟩
  · intro z hz
    change p (L.T' (L.T z+j))=p z
    rw[←L.proj _ (L.maps' (hmS hz)),L.right _ (hmS hz),E.per (L.maps hz) j,L.proj _ hz]
  · intro z hz
    change L.T' (L.T (L.T' z)+j)=L.T' (z+j)
    rw[L.right _ hz]
  · exact actual_based_deck_turn_bound hm hmh L hw hwi hNear j

theorem actual_shifted_marked_inverse_transition {Y:Set ℂ}{p P Q:ℂ→ℂ}{h k m C:ℝ}{N:Filter ℂ}
    (E:AF Y N P h)(L:ActualLiftedEnd p P h)(L':ActualLiftedEnd p Q k)
    (hm:0<m)(hmh:m≤h){w:ℂ}(hw:w∈S h)(hwi:w.im=h/2)(hNear:dd 0 (L.T' w)≤C)
    {d e:ℕ}(j:ℤ)(hj:|(j:ℝ)|≤d)
    {G Φ:ℂ→ℂ}(hGd:DifferentiableOn ℂ G (ball 0 1))(hGm:MapsTo G (ball 0 1) (ball 0 1))(hG0:G 0=0)
    (hΦd:DifferentiableOn ℂ Φ (S h))(hΦm:MapsTo Φ (S h) (S k))
    (hΦp:∀z∈S h,Φ (z+(e:ℂ))=Φ z+1)
    (hEq:∀z∈S h,L'.T' (Φ z)=G (L.T' z))
    {F R:ℂ→ℂ}(hR:∀z∈ball (0:ℂ) 1,F (R (G z))=R z)
    (hRp:∀u∈ball (0:ℂ) 1,∀v∈ball (0:ℂ) 1,p u=p v→R u=R v):
    ∃G₀ Φ₀:ℂ→ℂ,DifferentiableOn ℂ G₀ (ball 0 1)∧MapsTo G₀ (ball 0 1) (ball 0 1)∧
      dd 0 (G₀ 0)≤2*C+π*(d:ℝ)/m∧
      (∀z∈ball (0:ℂ) 1,F (R (G₀ z))=R z)∧
      DifferentiableOn ℂ Φ₀ (S h)∧MapsTo Φ₀ (S h) (S k)∧
      (∀z∈S h,Φ₀ (z+(e:ℂ))=Φ₀ z+1)∧
      (∀z∈S h,L'.T' (Φ₀ z)=G₀ (L.T' z))∧
      (∀z∈S h,Φ₀ z=Φ (z+j)):=by
  obtain ⟨D,hDd,hDm,hDp,hDL,hDmove⟩:=actual_based_end_deck_shift E L hm hmh hw hwi hNear j
  let G₀:=G∘D
  let Φ₀:=fun z=>Φ (z+j)
  have hShift:MapsTo (fun z:ℂ=>z+j) (S h) (S h):=fun _ hz=>add_mem hz j
  refine ⟨G₀,Φ₀,hGd.comp hDd hDm,hGm.comp hDm,?_,?_,
    hΦd.comp (by fun_prop) hShift,hΦm.comp hShift,?_,?_,fun _ _=>rfl⟩
  · have h0:(0:ℂ)∈ball 0 1:=by simp
    have H:=dd_map hGd hGm (show ‖(0:ℂ)‖<1 by simp) (mem_ball_zero_iff.1 (hDm h0))
    rw[hG0] at H
    exact H.trans (hDmove.trans (by gcongr))
  · intro z hz
    change F (R (G (D z)))=R z
    rw[hR _ (hDm hz),hRp _ (hDm hz) _ hz (hDp _ hz)]
  · intro z hz
    dsimp[Φ₀]
    rw[show z+(e:ℂ)+j=z+j+e by ring,hΦp _ (hShift hz)]
  · intro z hz
    change L'.T' (Φ (z+j))=G (D (L.T' z))
    rw[hEq _ (hShift hz),hDL _ hz]

end GeneralMultibrot.ActualNormalizedFilledEnd
