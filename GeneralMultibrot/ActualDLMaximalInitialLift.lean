/-
Private general-degree Multibrot. The genuine marked initial
liftability fiber of a vertical leaf is an exact maximal interval.
An incomplete maximal leaf escapes every compact subset of the
actual (nonproper) source by analytic local inverse continuation.
-/
module
public import GeneralMultibrot.CanonicalActualPartialLiftDomain
public import GeneralMultibrot.ActualAffineSmoothSubcurve

@[expose] public section
open Set Filter Topology Complex Function Metric
open GeneralMultibrot.FoliatedRectangleFlow (Bx isOpen_Bx)
open GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.UnboundedPLYLin (exists_local_inverse)
noncomputable section
namespace GeneralMultibrot.ActualDLMaximalInitialLift
set_option maxHeartbeats 2400000
variable {B:ℝ}{q f:ℂ→ℂ}{D:Set ℂ}(A:MarkedInitialLift B q f D)

def fiber (x:ℝ):Set ℝ:={t|linePt x t∈A.Good}

lemma fiber_open (x:ℝ):IsOpen (fiber A x):=
  A.actual_partial_lift_open_holomorphic.1.preimage (linePt_continuous x)

lemma fiber_sub (x:ℝ):fiber A x⊆Ioo (0:ℝ) 1:=by
  intro t ht
  have h:=A.actual_partial_lift_open_holomorphic.2.1 ht
  have hi:(linePt x t).im∈Ioo (0:ℝ) 1:=h.2
  simpa only [linePt_im] using hi

/-- Every nonempty genuine initial liftability fiber is the
exact maximal vertical interval (0,τ), with 0<τ≤1. -/
theorem actual_maximal_lift_interval (x:ℝ)(hNon:(fiber A x).Nonempty):
    ∃τ:ℝ,0<τ∧τ≤1∧fiber A x=Ioo 0 τ:=by
  let T:=fiber A x
  let τ:=sSup T
  have hBd:BddAbove T:=⟨1,fun t ht=>(fiber_sub A x ht).2.le⟩
  let t:=Classical.choose hNon
  have ht:t∈T:=Classical.choose_spec hNon
  have hτ:0<τ:=(fiber_sub A x ht).1.trans_le (le_csSup hBd ht)
  have hτ1:τ≤1:=csSup_le hNon (fun t ht=>(fiber_sub A x ht).2.le)
  refine ⟨τ,hτ,hτ1,?_⟩
  ext y;constructor
  · intro hy
    have hPos:= (fiber_sub A x hy).1
    obtain ⟨ε,hε,hBall⟩:=Metric.isOpen_iff.1 (fiber_open A x) y hy
    have hY:y+ε/2∈T:=hBall (by
      rw [mem_ball,Real.dist_eq,show y+ε/2-y=ε/2 by ring,abs_of_pos (half_pos hε)]
      exact half_lt_self hε)
    exact ⟨hPos,(by linarith :y<y+ε/2).trans_le (le_csSup hBd hY)⟩
  · intro hy
    obtain ⟨z,hz,hzy⟩:=exists_lt_of_lt_csSup hNon hy.2
    exact A.actual_good_downward hz hy.1 hzy.le

/-- A genuine low marked analytic branch on a uniform positive
tail supplies the nonempty initial liftability fiber. -/
theorem actual_seed_nonempty (x:ℝ)(hx:x∈Ioo 0 B)
    (hLow:∃ε>0,∃s∈Ioo (0:ℝ) 1,∀x'∈ball x ε,∀t∈Ioc 0 s,linePt x' t∈A.L):
    (fiber A x).Nonempty:=by
  obtain ⟨ε,hε,s,hs,hL⟩:=hLow
  let a:=A.seed∘linePt x
  have hSeg:MapsTo (linePt x) (Icc (s/2) s) A.L:=fun t ht=>
    hL x (mem_ball_self hε) t ⟨(half_pos hs.1).trans_le ht.1,ht.2⟩
  have hWitness:A.LiftWitness x s (s/2) a:=
    ⟨half_pos hs.1,half_lt_self hs.1,⟨ε,hε,fun x' hx' t ht=>hL x' hx' t ⟨ht.1,ht.2.trans (half_le_self hs.1.le)⟩⟩,
      A.seeddiff.continuousOn.comp (linePt_continuous x).continuousOn hSeg,
      A.seedmaps.comp hSeg,fun t ht=>A.seed_eq _ (hSeg ht),rfl⟩
  have hBx:linePt x s∈Bx B:=by
    change (linePt x s).re∈Ioo 0 B∧(linePt x s).im∈Ioo (0:ℝ) 1
    simpa only [linePt_re,linePt_im] using And.intro hx hs
  refine ⟨s, hBx, s/2,a,?_⟩
  simpa only [linePt_re,linePt_im] using hWitness

/-- On a true incomplete maximum τ<1 there is no interior
subsequential accumulation in the actual source. The proof glues
one of the already existing marked initial lifts to a local
analytic inverse at a supposed interior cluster point. -/
theorem actual_incomplete_lift_leaves_compact {x τ:ℝ}(hx:x∈Ioo 0 B)
    (hτ:0<τ)(hτ1:τ<1)(hInt:fiber A x=Ioo 0 τ)
    {C:Set ℂ}(hC:IsCompact C)(hCD:C⊆D):
    ∀ᶠ t:ℝ in 𝓝[<] τ,A.endpoint (linePt x t)∉C:=by
  let l:=𝓝[<] τ
  let b:=fun t:ℝ=>A.endpoint (linePt x t)
  have hGood:∀t∈Ioo 0 τ,linePt x t∈A.Good:=fun t ht=>show t∈fiber A x from hInt.symm ▸ ht
  have hT:∀ᶠ t:ℝ in l,t∈Ioo 0 τ:=Ioo_mem_nhdsLT hτ
  by_contra hNo
  have hFreq:∃ᶠ t:ℝ in l,b t∈C:=by simpa only [l,b,not_eventually,not_not] using hNo
  obtain ⟨z,hz,hCl⟩:=hC.exists_mapClusterPt_of_frequently (l:=l) (f:=b) hFreq
  have hzD:=hCD hz
  have hBτ:linePt x τ∈Bx B:=by
    change (linePt x τ).re∈Ioo 0 B∧(linePt x τ).im∈Ioo (0:ℝ) 1
    simpa only [linePt_re,linePt_im] using And.intro hx (show τ∈Ioo (0:ℝ) 1 from ⟨hτ,hτ1⟩)
  let p:=fun t:ℝ=>q (linePt x t)
  have hp:ContinuousAt p τ:=
    ((A.qdiff.continuousOn.continuousAt ((isOpen_Bx B).mem_nhds hBτ))).comp (linePt_continuous x).continuousAt
  have hEq:f∘b=ᶠ[l] p:=hT.mono fun t ht=>(A.endpoint_maps_eq (hGood t ht)).2
  have hClF:MapClusterPt (f z) l (f∘b):=
    MapClusterPt.continuousAt_comp (A.fdiff.continuousOn.continuousAt (A.Dopen.mem_nhds hzD)) hCl
  have hClP:MapClusterPt (f z) l p:=hEq.mapClusterPt_iff.mp hClF
  have hLim:Tendsto p l (𝓝 (p τ)):=hp.tendsto.mono_left nhdsWithin_le_nhds
  have hzEq:f z=p τ:=eq_of_nhds_neBot (hClP.clusterPt.mono hLim)
  have hAt:=A.fdiff.differentiableAt (A.Dopen.mem_nhds hzD)
  obtain ⟨k,hk,hkz,_,hKL,hKR⟩:=exists_local_inverse (A.fdiff.analyticOnNhd A.Dopen z hzD) hzEq hAt.hasDerivAt (A.fregular z hzD)
  have hKD:∀ᶠ w in 𝓝 (p τ),k w∈D:=hk.continuousAt (A.Dopen.mem_nhds (show k (p τ)∈D by rw [hkz];exact hzD))
  have hProp:∀ᶠ t in 𝓝 τ,AnalyticAt ℂ k (p t)∧k (p t)∈D∧f (k (p t))=p t:=
    hp.eventually (hk.eventually_analyticAt.and (hKD.and hKR))
  obtain ⟨ε,hε,hBall⟩:=Metric.eventually_nhds_iff_ball.mp hProp
  have hNear:∀ᶠ t:ℝ in l,t∈Ioo 0 τ∧t∈ball τ ε:=hT.and (mem_inf_of_left (Metric.ball_mem_nhds _ hε))
  obtain ⟨t₀,ht₀L,ht₀,ht₀ε⟩:=((hCl.frequently hKL).and_eventually hNear).exists
  have ht₀G:=hGood t₀ ht₀
  have ht₀Eq:k (p t₀)=b t₀:=by
    have htRel:f (b t₀)=p t₀:=(A.endpoint_maps_eq ht₀G).2
    rw [←htRel];exact ht₀L
  obtain ⟨ht₀Bx,s,a,ha⟩:=ht₀G
  have hEnd:a t₀=b t₀:=(A.endpoint_eq (hGood t₀ ht₀) (show A.LiftWitness x t₀ s a by
    simpa only [linePt_re,linePt_im] using ha)).symm
  have hW:A.LiftWitness x t₀ s a:=by simpa only [linePt_re,linePt_im] using ha
  rcases hW with ⟨hs,hst,hLow,haC,haD,haEq,ha₀⟩
  let t₁:=τ+min (ε/2) ((1-τ)/2)
  have ht₁:τ<t₁:=by dsimp [t₁];linarith [lt_min (half_pos hε) (half_pos (sub_pos.mpr hτ1))]
  have ht₁₁:t₁<1:=by dsimp [t₁];linarith [min_le_right (ε/2) ((1-τ)/2)]
  have h01:t₀<t₁:=ht₀.2.trans ht₁
  have hSeg:∀t∈Icc t₀ t₁,t∈ball τ ε:=by
    intro t ht
    rw [mem_ball,Real.dist_eq,abs_lt] at ht₀ε ⊢
    have ht₁ε:t₁<τ+ε:=by dsimp [t₁];linarith [min_le_left (ε/2) ((1-τ)/2)]
    exact ⟨by linarith [ht₀ε.1,ht.1],by linarith [ht₁ε,ht.2]⟩
  have hPtc(t:ℝ)(ht:t∈Icc t₀ t₁):ContinuousAt p t:=by
    have hBx:linePt x t∈Bx B:=by
      change (linePt x t).re∈Ioo 0 B∧(linePt x t).im∈Ioo (0:ℝ) 1
      simpa only [linePt_re,linePt_im] using And.intro hx (show t∈Ioo (0:ℝ) 1 from
        ⟨ht₀.1.trans_le ht.1,ht.2.trans_lt ht₁₁⟩)
    exact (A.qdiff.continuousOn.continuousAt ((isOpen_Bx B).mem_nhds hBx)).comp (linePt_continuous x).continuousAt
  have hkC:ContinuousOn (k∘p) (Icc t₀ t₁):=fun t ht=>
    ((hBall _ (hSeg t ht)).1.continuousAt.comp (hPtc t ht)).continuousWithinAt
  let a':ℝ→ℂ:=fun t=>if t≤t₀ then a t else k (p t)
  have hLeft:EqOn a' a (Icc s t₀):=fun t ht=>if_pos ht.2
  have hRight:EqOn a' (k∘p) (Icc t₀ t₁):=by
    intro t ht
    by_cases he:t≤t₀
    · have htEq:t=t₀:=le_antisymm he ht.1
      subst t
      simp only [a',le_refl,ite_true,Function.comp_apply]
      exact hEnd.trans ht₀Eq.symm
    · exact if_neg he
  have hA':ContinuousOn a' (Icc s t₁):=by
    rw [←Icc_union_Icc_eq_Icc hst.le h01.le]
    exact ContinuousOn.union_of_isClosed (haC.congr hLeft) (hkC.congr hRight) isClosed_Icc isClosed_Icc
  have hA'D:MapsTo a' (Icc s t₁) D:=by
    intro t ht
    by_cases he:t≤t₀
    · rw [hLeft ⟨ht.1,he⟩];exact haD ⟨ht.1,he⟩
    · have ht':t∈Icc t₀ t₁:=⟨(lt_of_not_ge he).le,ht.2⟩
      rw [hRight ht'];exact (hBall _ (hSeg t ht')).2.1
  have hA'Eq:∀t∈Icc s t₁,f (a' t)=q (linePt x t):=by
    intro t ht
    by_cases he:t≤t₀
    · rw [hLeft ⟨ht.1,he⟩];exact haEq _ ⟨ht.1,he⟩
    · have ht':t∈Icc t₀ t₁:=⟨(lt_of_not_ge he).le,ht.2⟩
      rw [hRight ht'];exact (hBall _ (hSeg t ht')).2.2
  have hB₁:linePt x t₁∈Bx B:=by
    change (linePt x t₁).re∈Ioo 0 B∧(linePt x t₁).im∈Ioo (0:ℝ) 1
    simpa only [linePt_re,linePt_im] using And.intro hx (show t₁∈Ioo (0:ℝ) 1 from ⟨hτ.trans ht₁,ht₁₁⟩)
  have hW':A.LiftWitness x t₁ s a':=⟨hs,hst.trans h01,hLow,hA',hA'D,hA'Eq,
    (hLeft ⟨le_rfl,hst.le⟩).trans ha₀⟩
  have hG₁:t₁∈fiber A x:=⟨hB₁,s,a',by simpa only [linePt_re,linePt_im] using hW'⟩
  rw [hInt] at hG₁
  exact not_lt_of_ge ht₁.le hG₁.2

end GeneralMultibrot.ActualDLMaximalInitialLift
