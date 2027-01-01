/- Specialized deck transport for the normalized unicritical
return z^d. Equality of the selected analytic inverse branch
is proved directly from equality of d-th powers and one physical
mark, rather than lifting a general polynomial return's homotopy.
An inclusion with degree-one marking then supplies the exact
one-turn relation along the designated lifted target strip. -/
module
public import GeneralMultibrot.ActualDeckFollowPinnedMark
public import GeneralMultibrot.PowerCovering
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.PowerCovering GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1800000

theorem actual_power_inverse_deck_transport {d e:ℕ}(hd:0<d)(he:0<e)
    {Y:Set ℂ}{p P Q:ℂ→ℂ}{h k:ℝ}(hp:Univ Y p)(hk:0<k)
    (h0:(0:ℂ)∉Y)
    (L:ActualLiftedEnd p P h)(N:ActualLiftedEnd p Q k)
    {V G f B T:ℂ→ℂ}
    (hV:DifferentiableOn ℂ V (ball 0 1))
    (hG:DifferentiableOn ℂ G (ball 0 1))(hGm:MapsTo G (ball 0 1) (ball 0 1))
    (hPow:∀z∈ball (0:ℂ) 1,(V z)^d=p z)
    (hComp:∀z∈ball (0:ℂ) 1,p (G z)=f (V z))
    (hBd:DifferentiableOn ℂ B (S (k/e)))
    (hBpow:∀u∈S (k/e),(B u)^d=Q ((e:ℂ)*u))
    (hT:DifferentiableOn ℂ T (S (k/e)))
    (hTm:MapsTo T (S (k/e)) (S h))
    (hTcomp:∀u∈S (k/e),P (T u)=f (B u))
    (hTper:∀u∈S (k/e),T (u+1)=T u+1)
    {a:ℂ}(ha:a∈S k)
    (hPinB:V (N.T' a)=B (a/(e:ℂ)))
    (hPinG:G (N.T' a)=L.T' (T (a/(e:ℂ)))):
    ∀z∈S k,G (N.T' (z+(e:ℂ)))=L.T' (L.T (G (N.T' z))+1):=by
  have heR:0<(e:ℝ):=by exact_mod_cast he
  have heC:(e:ℂ)≠0:=Nat.cast_ne_zero.2 (Nat.ne_of_gt he)
  have hScale:MapsTo (fun z:ℂ=>z/(e:ℂ)) (S k) (S (k/e)):=by
    intro z hz
    have him: (z/(e:ℂ)).im=z.im/(e:ℝ):=by
      rw [show (e:ℂ)=((e:ℝ):ℂ) by push_cast <;> rfl,Complex.div_ofReal_im]
    change 0<(z/(e:ℂ)).im∧(z/(e:ℂ)).im<k/e
    rw[him]
    exact ⟨div_pos hz.1 heR,(div_lt_div_iff_of_pos_right heR).2 hz.2⟩
  let X:ℂ→ℂ:=V∘N.T'
  let Z:ℂ→ℂ:=fun z=>B (z/(e:ℂ))
  have hXc:ContinuousOn X (S k):=(hV.comp N.diff' N.maps').continuousOn
  have hZc:ContinuousOn Z (S k):=(hBd.comp (by fun_prop) hScale).continuousOn
  have hPQ:∀z∈S k,p (N.T' z)=Q z:=by
    intro z hz
    rw [←N.proj _ (N.maps' hz),N.right _ hz]
  have hXpow:∀z∈S k,(X z)^d=Q z:=fun z hz=>(hPow _ (N.maps' hz)).trans (hPQ _ hz)
  have hZpow:∀z∈S k,(Z z)^d=Q z:=by
    intro z hz
    change (B (z/(e:ℂ)))^d=Q z
    rw [hBpow _ (hScale hz),mul_div_cancel₀ z heC]
  have hZne:∀z∈S k,Z z≠0:=by
    intro z hz h
    have hQ:=hPQ z hz
    have hM:=hp.maps (N.maps' hz)
    rw [hQ,←hZpow z hz,h,zero_pow (Nat.ne_of_gt hd)] at hM
    exact h0 hM
  have hXZ:EqOn X Z (S k):=eq_of_npow_eq hd (convex_S k).isPreconnected
    hXc hZc (fun z hz=>(hXpow _ hz).trans (hZpow _ hz).symm) hZne ha hPinB
  let U:ℂ→ℂ:=G∘N.T'
  let W:ℂ→ℂ:=fun z=>L.T' (T (z/(e:ℂ)))
  have hUd:DifferentiableOn ℂ U (S k):=hG.comp N.diff' N.maps'
  have hUm:MapsTo U (S k) (ball 0 1):=hGm.comp N.maps'
  have hWd:DifferentiableOn ℂ W (S k):=L.diff'.comp (hT.comp (by fun_prop) hScale) (hTm.comp hScale)
  have hWm:MapsTo W (S k) (ball 0 1):=L.maps'.comp (hTm.comp hScale)
  have hUW:∀z∈S k,p (U z)=p (W z):=by
    intro z hz
    change p (G (N.T' z))=p (L.T' (T (z/(e:ℂ))))
    have hTT:=hTm (hScale hz)
    rw [hComp _ (N.maps' hz),show V (N.T' z)=B (z/(e:ℂ)) from hXZ hz,
      ←L.proj _ (L.maps' hTT),L.right _ hTT,hTcomp _ (hScale hz)]
  let a₀:=cs k a
  have ha₀:a₀∈ball (0:ℂ) 1:=cs_mem hk ha
  have hds:MapsTo (ds k) (ball 0 1) (S k):=fun z hz=>ds_mem hk hz
  have heq:EqOn (U∘ds k) (W∘ds k) (ball (0:ℂ) 1):=
    hp.lift_unique (hUd.comp (ds_diff k) hds) (hWd.comp (ds_diff k) hds)
      (hUm.comp hds) (fun z hz=>hUW _ (hds hz)) ha₀ (by
        change U (ds k (cs k a))=W (ds k (cs k a))
        rw [ds_cs hk ha]
        exact hPinG)
  have hEq:∀z∈S k,G (N.T' z)=L.T' (T (z/(e:ℂ))):=by
    intro z hz
    have H:=heq (cs_mem hk hz)
    change U (ds k (cs k z))=W (ds k (cs k z)) at H
    rwa [ds_cs hk hz] at H
  intro z hz
  have hzE:z+(e:ℂ)∈S k:=by simpa [S] using hz
  rw [hEq _ hzE,hEq _ hz,L.right _ (hTm (hScale hz)),
    show (z+(e:ℂ))/(e:ℂ)=z/(e:ℂ)+1 by rw[add_div,div_self heC],hTper _ (hScale hz)]

end GeneralMultibrot.ActualNormalizedFilledEnd
