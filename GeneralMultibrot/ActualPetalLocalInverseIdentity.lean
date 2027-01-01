/- Actual based local petal annulus provides the global degree-e
backward deck relation. The return between local rings need NOT
be expressed as an affine strip map: its checked exact deck period
suffices. Use the direct normalized d-th power root uniqueness
twice, plus one actual based disk equality, so no general
path-homotopy classification is needed for the cyclic axes. -/
module
public import GeneralMultibrot.ActualPowerInverseDeckTransport
public import GeneralMultibrot.ActualPetalNestedMarkCalibration
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.PowerCovering
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2000000

theorem actual_petal_local_inverse_identity {d e:ℕ}(hd:0<d)
    {Y:Set ℂ}{p P Q:ℂ→ℂ}{h k m:ℝ}(hp:Univ Y p)(hk:0<k)(hm:0<m)
    (h0:(0:ℂ)∉Y)
    (L:ActualLiftedEnd p P h)(N:ActualLiftedEnd p Q k)
    {V G f B T R:ℂ→ℂ}
    (hV:DifferentiableOn ℂ V (ball 0 1))
    (hG:DifferentiableOn ℂ G (ball 0 1))(hGm:MapsTo G (ball 0 1) (ball 0 1))
    (hPow:∀z∈ball (0:ℂ) 1,(V z)^d=p z)
    (hComp:∀z∈ball (0:ℂ) 1,p (G z)=f (V z))
    (hBd:DifferentiableOn ℂ B (S m))(hBper:∀u∈S m,B (u+1)=B u)
    (hR:DifferentiableOn ℂ R (S m))(hRm:MapsTo R (S m) (S k))
    (hBpow:∀u∈S m,(B u)^d=Q (R u))
    (hRper:∀u∈S m,R (u+1)=R u+e)
    (hT:DifferentiableOn ℂ T (S m))(hTm:MapsTo T (S m) (S h))
    (hTcomp:∀u∈S m,P (T u)=f (B u))
    (hTper:∀u∈S m,T (u+1)=T u+1)
    {a:ℂ}(ha:a∈S m)
    (hPinV:V (N.T' (R a))=B a)
    (hPinG:G (N.T' (R a))=L.T' (T a))
    :∀u∈S m,G (N.T' (R u))=L.T' (T u):=by
  have hPQ:∀z∈S k,p (N.T' z)=Q z:=by
    intro z hz
    rw [←N.proj _ (N.maps' hz),N.right _ hz]
  let X:ℂ→ℂ:=fun u=>V (N.T' (R u))
  have hXc:ContinuousOn X (S m):= (hV.comp (N.diff'.comp hR hRm) (N.maps'.comp hRm)).continuousOn
  have hXpow:∀u∈S m,(X u)^d=(B u)^d:=by
    intro u hu
    change (V (N.T' (R u)))^d=(B u)^d
    rw[hPow _ (N.maps' (hRm hu)),hPQ _ (hRm hu),hBpow _ hu]
  have hBne:∀u∈S m,B u≠0:=by
    intro u hu he
    have hQ:=hp.maps (N.maps' (hRm hu))
    rw[hPQ _ (hRm hu),←hBpow _ hu,he,zero_pow (Nat.ne_of_gt hd)] at hQ
    exact h0 hQ
  have hXB:EqOn X B (S m):=eq_of_npow_eq hd (convex_S m).isPreconnected
    hXc hBd.continuousOn hXpow hBne ha hPinV
  let U:ℂ→ℂ:=fun u=>G (N.T' (R u))
  let W:ℂ→ℂ:=L.T'∘T
  have hUd:DifferentiableOn ℂ U (S m):=hG.comp (N.diff'.comp hR hRm) (N.maps'.comp hRm)
  have hUm:MapsTo U (S m) (ball 0 1):=hGm.comp (N.maps'.comp hRm)
  have hWd:DifferentiableOn ℂ W (S m):=L.diff'.comp hT hTm
  have hWm:MapsTo W (S m) (ball 0 1):=L.maps'.comp hTm
  have hUW:∀u∈S m,p (U u)=p (W u):=by
    intro u hu
    change p (G (N.T' (R u)))=p (L.T' (T u))
    rw[hComp _ (N.maps' (hRm hu)),show V (N.T' (R u))=B u from hXB hu,
      ←L.proj _ (L.maps' (hTm hu)),L.right _ (hTm hu),hTcomp _ hu]
  have hds:MapsTo (ds m) (ball 0 1) (S m):=fun z hz=>ds_mem hm hz
  have hUW₀:EqOn (U∘ds m) (W∘ds m) (ball (0:ℂ) 1):=
    hp.lift_unique (hUd.comp (ds_diff m) hds) (hWd.comp (ds_diff m) hds)
      (hUm.comp hds) (fun z hz=>hUW _ (hds hz)) (cs_mem hm ha) (by
        change U (ds m (cs m a))=W (ds m (cs m a))
        rw[ds_cs hm ha]
        exact hPinG)
  have hUW':∀u∈S m,G (N.T' (R u))=L.T' (T u):=by
    intro u hu
    have H:=hUW₀ (cs_mem hm hu)
    change U (ds m (cs m u))=W (ds m (cs m u)) at H
    rwa[ds_cs hm hu] at H
  exact hUW'

end GeneralMultibrot.ActualNormalizedFilledEnd
