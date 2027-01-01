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

theorem actual_petal_local_deck_calibration {d e:ℕ}(hd:0<d)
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
    (hAQ:∀z∈S k,Q (z+(e:ℂ))=Q z):
    (∀z∈S k,p (G (N.T' (z+(e:ℂ))))=p (G (N.T' z)))∧
    ∃z∈S k,G (N.T' (z+(e:ℂ)))=L.T' (L.T (G (N.T' z))+1):=by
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
  have ha1:a+1∈S m:=by simpa[S] using ha
  have hRZ: R a+(e:ℂ)=R (a+1):=(hRper _ ha).symm
  have hBase:V (N.T' (R a+(e:ℂ)))=V (N.T' (R a)):=by
    -- Both returns have the same power; the local source's physical
    -- deck supplies equality at the chosen seed as soon as B(u+1)=B(u).
    rw[hRZ,show V (N.T' (R (a+1)))=B (a+1) from hXB ha1,hPinV]
    -- This equality follows from the actual periodic source chart.
    exact hBper a ha
  have hShift:MapsTo (fun z:ℂ=>z+(e:ℂ)) (S k) (S k):=fun z hz=>by simpa[S] using hz
  let X₁:ℂ→ℂ:=fun z=>V (N.T' (z+(e:ℂ)))
  let X₂:ℂ→ℂ:=V∘N.T'
  have hX₂c:ContinuousOn X₂ (S k):=(hV.comp N.diff' N.maps').continuousOn
  have hX₁c:ContinuousOn X₁ (S k):=hX₂c.comp (by fun_prop) hShift
  have hPowEq:∀z∈S k,(X₁ z)^d=(X₂ z)^d:=by
    intro z hz
    change (V (N.T' (z+(e:ℂ))))^d=(V (N.T' z))^d
    rw[hPow _ (N.maps' (hShift hz)),hPow _ (N.maps' hz),hPQ _ (hShift hz),hPQ _ hz,hAQ _ hz]
  have hNZ:∀z∈S k,X₂ z≠0:=by
    intro z hz he
    have H:=hp.maps (N.maps' hz)
    rw[←hPow _ (N.maps' hz),show V (N.T' z)=0 from he,zero_pow (Nat.ne_of_gt hd)] at H
    exact h0 H
  have hSame:EqOn X₁ X₂ (S k):=eq_of_npow_eq hd (convex_S k).isPreconnected
    hX₁c hX₂c hPowEq hNZ (hRm ha) hBase
  refine ⟨?_,R a,hRm ha,?_⟩
  · intro z hz
    rw[hComp _ (N.maps' (hShift hz)),hComp _ (N.maps' hz),show V (N.T' (z+(e:ℂ)))=V (N.T' z) from hSame hz]
  · rw[hRZ,hUW' _ ha1,hUW' _ ha,L.right _ (hTm ha),hTper _ ha]

end GeneralMultibrot.ActualNormalizedFilledEnd
