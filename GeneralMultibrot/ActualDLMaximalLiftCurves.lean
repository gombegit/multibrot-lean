/-
Private general-degree Multibrot. Actual maximal marked analytic
leaf gives a normalized smooth proper source prefix with literal
projected Subcurve. Complete leaves either escape all compact
subsets or eventually lie in the actual marked inverse collar,
approaching the compact filled set (no individual point landing).
-/
module
public import GeneralMultibrot.ActualDLMaximalInitialLift
public import GeneralMultibrot.ActualFullLiftTrimMetric

@[expose] public section
open Set Filter Topology Complex Function Metric MeasureTheory
open GeneralMultibrot.FoliatedRectangleFlow (Bx isOpen_Bx)
open GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.CanonicalIdeal (smoothCurve_eqOn local_lift_eq)
open GeneralMultibrot.ActualAffineSmoothSubcurve
noncomputable section
namespace GeneralMultibrot.ActualDLMaximalInitialLift
set_option maxHeartbeats 2600000
local notation "Ipar" => Ioo (0:ℝ) 1
variable {B:ℝ}{q f:ℂ→ℂ}{D:Set ℂ}(A:MarkedInitialLift B q f D)

def normalizedLift (x τ:ℝ):ℝ→ℂ:=fun t=>A.endpoint (linePt x (τ*t))
def targetLeaf (F:ℂ→ℂ)(x:ℝ):ℝ→ℂ:=F∘linePt x

include A in
lemma targetLeaf_diff {x:ℝ}(hx:x∈Ioo 0 B):DifferentiableOn ℝ (targetLeaf q x) Ipar:=by
  have hl:MapsTo (linePt x) Ipar (Bx B):=by
    intro t ht
    change (linePt x t).re∈Ioo 0 B∧(linePt x t).im∈Ioo (0:ℝ) 1
    simpa only [linePt_re,linePt_im] using And.intro hx ht
  exact (A.qdiff.restrictScalars ℝ).comp (by unfold linePt;fun_prop) hl

/-- The actual maximal normalized source prefix, smooth on its
true positive-time interval, projects onto a literal affine
subcurve of the original target leaf (W1/W3). -/
theorem actual_maximal_normalized_lift {x:ℝ}(hx:x∈Ioo 0 B)(hNon:(fiber A x).Nonempty):
    ∃τ:ℝ,0<τ∧τ≤1∧fiber A x=Ioo 0 τ∧
      ∃(gd:DifferentiableOn ℝ (normalizedLift A x τ) Ipar)
        (gm:MapsTo (normalizedLift A x τ) Ipar D),
        (∀t∈Ipar,f (normalizedLift A x τ t)=targetLeaf q x (τ*t))∧
        Subcurve (smoothCurve (targetLeaf q x) (targetLeaf_diff A hx).continuousOn)
          (smoothCurve (f∘normalizedLift A x τ) (A.fdiff.continuousOn.comp gd.continuousOn gm))∧
        (τ<1→∀C:Set ℂ,IsCompact C→C⊆D→∀ᶠ t:ℝ in 𝓝[<] 1,normalizedLift A x τ t∉C):=by
  obtain ⟨τ,hτ,hτ1,hInt⟩:=actual_maximal_lift_interval A x hNon
  let g:=normalizedLift A x τ
  have hTm:MapsTo (fun t:ℝ=>τ*t) Ipar Ipar:=by
    intro t ht
    exact ⟨mul_pos hτ ht.1,(mul_lt_mul_of_pos_left ht.2 hτ).trans_le (by simpa using hτ1)⟩
  have hG:MapsTo (fun t:ℝ=>linePt x (τ*t)) Ipar A.Good:=by
    intro t ht
    have hMem:τ*t∈Ioo 0 τ:=⟨mul_pos hτ ht.1,by nlinarith [mul_pos (sub_pos.mpr ht.2) hτ]⟩
    exact show τ*t∈fiber A x from hInt.symm ▸ hMem
  have hd1:DifferentiableOn ℝ (fun t:ℝ=>linePt x (τ*t)) Ipar:=by unfold linePt;fun_prop
  have gd:DifferentiableOn ℝ g Ipar:=(A.actual_partial_lift_open_holomorphic.2.2.1.restrictScalars ℝ).comp hd1 hG
  have gm:MapsTo g Ipar D:=fun t ht=>(A.endpoint_maps_eq (hG ht)).1
  have hRel:∀t∈Ipar,f (g t)=targetLeaf q x (τ*t):=fun t ht=>(A.endpoint_maps_eq (hG ht)).2
  refine ⟨τ,hτ,hτ1,hInt,gd,gm,hRel,?_,?_⟩
  · obtain ⟨sd,hSub⟩:=actual_affine_smooth_subcurve (targetLeaf_diff A hx) (p:=0) (a:=τ) hτ.ne'
      (show MapsTo (fun t:ℝ=>0+t*τ) Ipar Ipar by simpa only [zero_add,mul_comm] using hTm)
    have he:EqOn (fun t:ℝ=>targetLeaf q x (0+t*τ)) (f∘g) Ipar:=fun t ht=>by
      simp only [zero_add,Function.comp_apply,mul_comm t τ]
      exact (hRel t ht).symm
    rw [smoothCurve_eqOn he] at hSub
    exact hSub
  · intro ht C hC hCD
    have hExit:=actual_incomplete_lift_leaves_compact A hx hτ ht hInt hC hCD
    have hLim:Tendsto (fun t:ℝ=>τ*t) (𝓝[<] (1:ℝ)) (𝓝[<] τ):=by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · have hc:Continuous (fun t:ℝ=>τ*t):=continuous_const.mul continuous_id
        simpa only [mul_one] using (hc.continuousAt (x:=(1:ℝ))).tendsto.mono_left
          (show 𝓝[<] (1:ℝ)≤𝓝 (1:ℝ) from nhdsWithin_le_nhds)
      · exact (show ∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),t∈Iio (1:ℝ) from self_mem_nhdsWithin).mono
          fun t ht=>by change τ*t<τ; nlinarith [mul_pos hτ (sub_pos.mpr ht)]
    exact hLim.eventually hExit

/-- For a complete lift with target approaching a real compact
filled set, either the source escapes every compact subset or
it eventually agrees with its genuinely marked inverse collar
and approaches the filled set itself. Physical point landing
of the target ray is NOT required. -/
theorem actual_complete_lift_collar_or_escape {x:ℝ}
    (hInt:fiber A x=Ioo (0:ℝ) 1)
    {T O:Set ℂ}(hT:IsCompact T)(hTO:T⊆O)(hOo:IsOpen O)(hOD:O⊆D)
    (hInj:InjOn f O)(hInvT:D∩f⁻¹'(f '' T)⊆T)
    (hTarget:Tendsto (targetLeaf q x) (𝓝[<] (1:ℝ)) (𝓝ˢ (f '' T))):
    (∀C:Set ℂ,IsCompact C→C⊆D→∀ᶠ t:ℝ in 𝓝[<] 1,A.endpoint (linePt x t)∉C)∨
      ((∀ᶠ t:ℝ in 𝓝[<] 1,A.endpoint (linePt x t)=invFunOn f O (targetLeaf q x t))∧
       Tendsto (fun t:ℝ=>A.endpoint (linePt x t)) (𝓝[<] (1:ℝ)) (𝓝ˢ T)):=by
  let l:=𝓝[<] (1:ℝ)
  let b:=fun t:ℝ=>A.endpoint (linePt x t)
  let p:=targetLeaf q x
  have hGood:∀t∈Ipar,linePt x t∈A.Good:=fun t ht=>show t∈fiber A x from hInt.symm ▸ ht
  have hT0:∀ᶠ t:ℝ in l,t∈Ipar:=Ioo_mem_nhdsLT one_pos
  have hRel:∀t∈Ipar,f (b t)=p t:=fun t ht=>(A.endpoint_maps_eq (hGood t ht)).2
  by_cases hEsc:∀C:Set ℂ,IsCompact C→C⊆D→∀ᶠ t:ℝ in l,b t∉C
  · exact Or.inl hEsc
  right
  push_neg at hEsc
  obtain ⟨C,hC,hCD,hFreq⟩:=hEsc
  obtain ⟨z,hz,hCl⟩:=hC.exists_mapClusterPt_of_frequently (l:=l) (f:=b) hFreq
  have hzD:=hCD hz
  have hEq:f∘b=ᶠ[l] p:=hT0.mono hRel
  have hClP:MapClusterPt (f z) l p:=hEq.mapClusterPt_iff.mp
    (MapClusterPt.continuousAt_comp (A.fdiff.continuousOn.continuousAt (A.Dopen.mem_nhds hzD)) hCl)
  have hTc:IsCompact (f '' T):=hT.image_of_continuousOn (A.fdiff.continuousOn.mono (hTO.trans hOD))
  have hzT:z∈T:=by
    apply hInvT
    refine ⟨hzD,?_⟩
    change f z∈f '' T
    by_contra hn
    have hd:Disjoint (𝓝 (f z)) (𝓝ˢ (f '' T)):=disjoint_nhds_nhdsSet.2 (by rw [hTc.isClosed.closure_eq];exact hn)
    exact (hClP.clusterPt.mono hTarget).ne (disjoint_iff.mp hd)
  have hzO:=hTO hzT
  let k:=invFunOn f O
  have hUL:IsOpen (f '' O):=TauCeti.isOpen_image_of_differentiableOn_of_injOn hOo (A.fdiff.mono hOD) hInj
  have kd:DifferentiableOn ℂ k (f '' O):=DifferentiableOn.invFunOn (A.fdiff.mono hOD) hOo hInj
  have hKleft(z:ℂ)(hz:z∈O):k (f z)=z:=hInj.leftInvOn_invFunOn hz
  have hKD:MapsTo k (f '' O) D:=by rintro y ⟨v,hv,rfl⟩;rw [hKleft v hv];exact hOD hv
  have hKright:∀y∈f '' O,f (k y)=y:=by rintro y ⟨v,hv,rfl⟩;rw [hKleft v hv]
  have hEv:∀ᶠ t:ℝ in l,p t∈f '' O:=hTarget.eventually (hUL.mem_nhdsSet.mpr (image_mono hTO))
  obtain ⟨r,hr,hTail⟩:=mem_nhdsLT_iff_exists_Ioo_subset.1 hEv
  let r':=max 0 r
  have hr':r'<1:=max_lt one_pos hr
  let J:=Ioo r' (1:ℝ)
  have hJI:J⊆Ipar:=fun t ht=>⟨(le_max_left 0 r).trans_lt ht.1,ht.2⟩
  have hJE:MapsTo p J (f '' O):=fun t ht=>hTail ⟨(le_max_right 0 r).trans_lt ht.1,ht.2⟩
  have hJGood:MapsTo (linePt x) J A.Good:=fun t ht=>hGood t (hJI ht)
  have hbC:ContinuousOn b J:=A.actual_partial_lift_open_holomorphic.2.2.1.continuousOn.comp (linePt_continuous x).continuousOn hJGood
  have hpC:ContinuousOn p J:=A.qdiff.continuousOn.comp (linePt_continuous x).continuousOn
    (fun t ht=>(A.actual_partial_lift_open_holomorphic.2.1 (hJGood ht)))
  obtain ⟨t₀,ht₀O,ht₀J⟩:=((hCl.frequently (hOo.mem_nhds hzO)).and_eventually
    (show ∀ᶠ t:ℝ in l,t∈J from Ioo_mem_nhdsLT hr')).exists
  have he₀:b t₀=k (p t₀):=by rw [←hRel t₀ (hJI ht₀J),hKleft _ ht₀O]
  have he:=local_lift_eq (q:=f) (convex_Ioo r' (1:ℝ)).isPreconnected hbC (kd.continuousOn.comp hpC hJE)
    (fun t ht=>A.local_inj _ (A.endpoint_maps_eq (hJGood ht)).1)
    (fun t ht=>(hRel t (hJI ht)).trans (hKright _ (hJE ht)).symm) ht₀J he₀
  have hEqEv:∀ᶠ t:ℝ in l,b t=k (p t):=(show ∀ᶠ t:ℝ in l,t∈J from Ioo_mem_nhdsLT hr').mono he
  refine ⟨hEqEv,?_⟩
  intro V hV
  change ∀ᶠ t:ℝ in l,b t∈V
  obtain ⟨W,hWo,hTW,hWV⟩:=mem_nhdsSet_iff_exists.mp hV
  have hOW:IsOpen (O∩W):=hOo.inter hWo
  have hFW:IsOpen (f '' (O∩W)):=TauCeti.isOpen_image_of_differentiableOn_of_injOn hOW
    (A.fdiff.mono (inter_subset_left.trans hOD)) (hInj.mono inter_subset_left)
  have hVev:∀ᶠ t:ℝ in l,p t∈f '' (O∩W):=hTarget.eventually (hFW.mem_nhdsSet.mpr (image_mono (subset_inter hTO hTW)))
  filter_upwards [hEqEv,hVev] with t ht ⟨y,hy,heY⟩
  rw [ht,←heY,hKleft y hy.1]
  exact hWV hy.2

end GeneralMultibrot.ActualDLMaximalInitialLift
