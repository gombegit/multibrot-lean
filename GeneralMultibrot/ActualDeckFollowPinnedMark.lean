/- Global exact deck-follow relation from one actual pinned marked
lift and the true period of the inverse physical branch. Covering
uniqueness propagates the equality on the whole universal strip.
This retains the designated target line rather than choosing an
arbitrary lift that happens to have the same physical projection. -/
module
public import GeneralMultibrot.ActualLiftedEndStrip
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1800000

theorem actual_deck_follow_from_pinned_mark {Y:Set ℂ}
    {P Q R:ℂ→ℂ}{N:Filter ℂ}{h k:ℝ}
    (hP:Univ Y P)(A:AF Y N Q h)(hk:0<k)
    (L:ActualLiftedEnd P Q h)(T:ActualLiftedEnd P R k)
    {G:ℂ→ℂ}(hG:DifferentiableOn ℂ G (ball 0 1))
    (hGm:MapsTo G (ball 0 1) (ball 0 1))
    {e:ℕ}(hPhysical:∀z∈S k,
      P (G (T.T' (z+(e:ℂ))))=P (G (T.T' z)))
    {z₀:ℂ}(hz₀:z₀∈S k)
    (hPinned:G (T.T' (z₀+(e:ℂ)))=L.T' (L.T (G (T.T' z₀))+1)):
    ∀z∈S k,G (T.T' (z+(e:ℂ)))=L.T' (L.T (G (T.T' z))+1):=by
  let B:ℂ→ℂ:=G∘T.T'
  have hBd:DifferentiableOn ℂ B (S k):=hG.comp T.diff' T.maps'
  have hBm:MapsTo B (S k) (ball 0 1):=hGm.comp T.maps'
  have hShift:MapsTo (fun z:ℂ=>z+(e:ℂ)) (S k) (S k):=fun z hz=>
    by simpa [S] using hz
  let F₁:ℂ→ℂ:=fun z=>B (z+(e:ℂ))
  let F₂:ℂ→ℂ:=fun z=>L.T' (L.T (B z)+1)
  have hF₁d:DifferentiableOn ℂ F₁ (S k):=hBd.comp (by fun_prop) hShift
  have hF₁m:MapsTo F₁ (S k) (ball 0 1):=hBm.comp hShift
  have hLs:MapsTo (fun z:ℂ=>L.T (B z)+1) (S k) (S h):=fun z hz=>
    by simpa using CanonicalIdeal.add_mem (L.maps (hBm hz)) (1:ℤ)
  have hF₂d:DifferentiableOn ℂ F₂ (S k):=
    L.diff'.comp ((L.diff.comp hBd hBm).add_const _) hLs
  have hF₂m:MapsTo F₂ (S k) (ball 0 1):=L.maps'.comp hLs
  have hEq:∀z∈S k,P (F₁ z)=P (F₂ z):=by
    intro z hz
    have hBack:P (F₂ z)=P (B z):=by
      change P (L.T' (L.T (B z)+1))=P (B z)
      rw [←L.proj _ (hF₂m hz),L.right _ (hLs hz),A.period _ (L.maps (hBm hz)),
        L.proj _ (hBm hz)]
    exact (hPhysical z hz).trans hBack.symm
  let u₀:=cs k z₀
  have hu₀:u₀∈ball (0:ℂ) 1:=cs_mem hk hz₀
  have hds:MapsTo (ds k) (ball 0 1) (S k):=fun z hz=>ds_mem hk hz
  have he:EqOn (F₁∘ds k) (F₂∘ds k) (ball 0 1):=
    hP.lift_unique (hF₁d.comp (ds_diff k) hds) (hF₂d.comp (ds_diff k) hds)
      (hF₁m.comp hds) (fun z hz=>hEq _ (hds hz)) hu₀ (by
        change F₁ (ds k (cs k z₀))=F₂ (ds k (cs k z₀))
        rw [ds_cs hk hz₀]
        exact hPinned)
  intro z hz
  have H:=he (cs_mem hk hz)
  change F₁ (ds k (cs k z))=F₂ (ds k (cs k z)) at H
  rwa [ds_cs hk hz] at H

end GeneralMultibrot.ActualNormalizedFilledEnd
