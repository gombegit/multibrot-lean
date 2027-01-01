/- Independence of the genuine based peripheral line under a
common smaller petal neighborhood. Once the two complete global
strip lifts are calibrated over one same physical local annulus,
the only difference is an integer translation; hence the literal
middle line in the common based universal disk is identical. -/
module
public import GeneralMultibrot.ActualPetalRingBasedLift
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1400000

theorem actual_petal_based_line_uniqueness {Y:Set ℂ}{N:Filter ℂ}{p P:ℂ→ℂ}{h k:ℝ}
    (hp:Univ Y p)(E:AF Y N P h)
    (L M:ActualLiftedEnd p P h)
    {U V:ℂ→ℂ}(hUc:ContinuousOn U (S k))(hVc:ContinuousOn V (S k))
    (hUm:MapsTo U (S k) (S h))(hVm:MapsTo V (S k) (S h))
    (hEq:∀z∈S k,P (U z)=P (V z))
    (hNear:∀ε>0,∃z∈S k,(U z).im<ε∧(V z).im<ε)
    {a:ℂ}(ha:a∈S k)(hA:L.T' (U a)=0)(hB:M.T' (V a)=0):
    ∃n:ℤ,(∀z∈S h,L.T' z=M.T' (z+n))∧
      L.T' '' {z∈S h|z.im=h/2}=M.T' '' {z∈S h|z.im=h/2}:=by
  obtain ⟨n,hn⟩:=actual_petal_lower_pair_deck E hUc hVc hUm hVm hEq hNear
  have hShift:MapsTo (fun z:ℂ=>z+n) (S h) (S h):=fun z hz=>CanonicalIdeal.add_mem hz n
  let F:ℂ→ℂ:=L.T'
  let G:ℂ→ℂ:=fun z=>M.T' (z+n)
  have hFd:DifferentiableOn ℂ F (S h):=L.diff'
  have hFm:MapsTo F (S h) (ball 0 1):=L.maps'
  have hGd:DifferentiableOn ℂ G (S h):=M.diff'.comp (by fun_prop) hShift
  have hGm:MapsTo G (S h) (ball 0 1):=M.maps'.comp hShift
  have hP:∀z∈S h,p (F z)=p (G z):=by
    intro z hz
    change p (L.T' z)=p (M.T' (z+n))
    rw[←L.proj _ (L.maps' hz),L.right _ hz,←M.proj _ (M.maps' (hShift hz)),M.right _ (hShift hz),E.per hz n]
  have hb:U a∈S h:=hUm ha
  have hPin:F (U a)=G (U a):=by
    change L.T' (U a)=M.T' (U a+n)
    rw[←hn a ha,hA,hB]
  let z₀:=cs h (U a)
  have hz₀:z₀∈ball (0:ℂ) 1:=cs_mem E.h_pos hb
  have hds:MapsTo (ds h) (ball 0 1) (S h):=fun z hz=>ds_mem E.h_pos hz
  have H:EqOn (F∘ds h) (G∘ds h) (ball (0:ℂ) 1):=
    hp.lift_unique (hFd.comp (ds_diff h) hds) (hGd.comp (ds_diff h) hds)
      (hFm.comp hds) (fun z hz=>hP _ (hds hz)) hz₀ (by
        change F (ds h (cs h (U a)))=G (ds h (cs h (U a)))
        rw[ds_cs E.h_pos hb]
        exact hPin)
  have hLine:∀z∈S h,L.T' z=M.T' (z+n):=by
    intro z hz
    have H':=H (cs_mem E.h_pos hz)
    change F (ds h (cs h z))=G (ds h (cs h z)) at H'
    rwa[ds_cs E.h_pos hz] at H'
  refine ⟨n,hLine,subset_antisymm ?_ ?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨z+n,⟨hShift hz.1,by simpa using hz.2⟩,(hLine _ hz.1).symm⟩
  · rintro _ ⟨z,hz,rfl⟩
    have hz':z+(-n:ℤ)∈S h:=CanonicalIdeal.add_mem hz.1 (-n)
    have hE:z+((-n:ℤ):ℂ)+(n:ℂ)=z:=by push_cast;ring
    refine ⟨z+(-n:ℤ),⟨hz',by simpa using hz.2⟩,?_⟩
    rw[hLine _ hz',hE]

end GeneralMultibrot.ActualNormalizedFilledEnd
