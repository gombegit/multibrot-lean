/-
Actual selected lagged prefixes: the second sewing is seeded
by the SAME original target rectangle, but its physical
projection is compared with the given literal first-lag lifted
leaf v by true local lift uniqueness. Even a failed lift
charges an actual subarc of v, rather than an unrelated
physical target curve. Completed lifts have exactly the
required terminal contact. Source recovery, unverified.
-/
module
public import GeneralMultibrot.ActualDLDoubleSewnPrefixSeed
public import GeneralMultibrot.ActualDLH4LeafExtraction
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualDLMaximalInitialLift GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.CanonicalActualMarkedSmoothCoordinate
namespace GeneralMultibrot.ActualDLDoubleSewnPrefixSeed
set_option autoImplicit false
set_option maxHeartbeats 3000000
local notation "Ipar"=>Ioo (0:ℝ) 1

/-- A selected prefix of a genuine complete lagged vertical
leaf, preserving the actual lower point and same target times.
The prefix endpoint s is the chosen essential-gap start. -/
structure SelectedLaggedPrefix {r:ℝ}{q:ℂ→ℂ}{Y K Y' K' Z B B₀:Set ℂ}
    (R:FilledEnd Y K)(T:FilledEnd Y' K')(I:NestedInclusion R T)
    (C:FilledEnd Z (R.H ''B))(A:PrefixSeed (r:=r) (q:=q) (B₀:=B₀) R T I C) where
  x:ℝ
  s:ℝ
  hx:x∈Ioo 0 r
  hs:s∈Ipar
  p:ℂ
  hp:p∈B₀
  v:ℝ→ℂ
  vc:ContinuousOn v (Icc 0 1)
  vm:MapsTo v (Icc 0 1) R.D
  v0:v 0=R.H p
  physical:∀t∈Ipar,I.G (v t)=targetLeaf q x t
  low:∃ε>0,∃t∈Ipar,∀x'∈ball x ε,∀u∈Ioc 0 t,linePt x' u∈A.L.L

variable {r:ℝ}{q:ℂ→ℂ}{Y K Y' K' Z B B₀:Set ℂ}
variable {R:FilledEnd Y K}{T:FilledEnd Y' K'}{I:NestedInclusion R T}
variable {C:FilledEnd Z (R.H ''B)}{A:PrefixSeed (r:=r) (q:=q) (B₀:=B₀) R T I C}

theorem SelectedLaggedPrefix.vd (P:SelectedLaggedPrefix R T I C A):DifferentiableOn ℝ P.v Ipar:=
  actual_selected_smooth_analytic_lift R.Dopen I.diff I.regular
    (targetLeaf_diff A.L P.hx) (P.vc.mono Ioo_subset_Icc_self)
    (P.vm.mono_left Ioo_subset_Icc_self) P.physical

def SelectedLaggedPrefix.prefix (P:SelectedLaggedPrefix R T I C A):ℝ→ℂ:=fun t=>P.v (P.s*t)

theorem SelectedLaggedPrefix.prefixDiff (P:SelectedLaggedPrefix R T I C A):
    DifferentiableOn ℝ P.prefix Ipar:=by
  change DifferentiableOn ℝ (P.v∘fun t:ℝ=>P.s*t) Ipar
  apply P.vd.comp (by fun_prop)
  intro t ht
  exact ⟨mul_pos P.hs.1 ht.1,(mul_lt_mul_of_pos_left ht.2 P.hs.1).trans_le (by simpa using P.hs.2.le)⟩

/-- Complete earlier lift, or a genuine escaping earlier lift,
with the very same original lagged leaf v on its entire
actual positive-time projection interval. -/
structure LiteralSecondPrefix (P:SelectedLaggedPrefix R T I C A) where
  L:TruncatedPrefixLift A.L P.hx P.hs (C.H (R.H P.p))
  physical:∀t∈Ipar,C.Q (L.g t)=P.v (L.τ*t)
  overflow:Subcurve (smoothCurve P.prefix P.prefixDiff.continuousOn)
    (smoothCurve (C.Q∘ L.g) (C.Qdiff.continuousOn.comp L.gd.continuousOn L.gm))
  terminal:L.τ=P.s→L.g 1∈C.D→Tendsto L.g (𝓝[<] (1:ℝ)) (𝓝 (L.g 1))→C.Q (L.g 1)=P.v P.s

theorem actual_regular_near_injection {U:Set ℂ}{F:ℂ→ℂ}(hU:IsOpen U)
    (Fd:DifferentiableOn ℂ F U)(Fn:∀z∈U,deriv F z≠0)(z:ℂ)(hz:z∈U):
    ∃O,IsOpen O∧z∈O∧InjOn F O:=by
  have hd:HasStrictDerivAt F (deriv F z) z:=(Fd.analyticAt (hU.mem_nhds hz)).hasStrictDerivAt
  let e:OpenPartialHomeomorph ℂ ℂ:=(hd.hasStrictFDerivAt_equiv (Fn z hz)).toOpenPartialHomeomorph F
  exact ⟨e.source,e.open_source,(hd.hasStrictFDerivAt_equiv (Fn z hz)).mem_toOpenPartialHomeomorph_source,e.injOn⟩

theorem actual_literal_second_prefix (P:SelectedLaggedPrefix R T I C A)
    (hPB:P.p∈B):
    Nonempty (LiteralSecondPrefix P):=by
  have hpC:C.H (R.H P.p)∈C.D:=A.subO (A.capO (mem_image_of_mem _ (mem_image_of_mem _ P.hp)))
  have hpR:R.H P.p∈R.D:=P.v0 ▸ P.vm (by norm_num : (0:ℝ)∈Icc 0 1)
  have hQP:C.Q (C.H (R.H P.p))=R.H P.p:=C.QH (C.KV (mem_image_of_mem _ hPB))
  have hVlim:Tendsto P.v (𝓝[>] (0:ℝ)) (𝓝 (R.H P.p)):=by
    rw [←P.v0]
    refine (P.vc (0:ℝ) (by norm_num)).mono_left ?_
    change 𝓝[>] (0:ℝ)≤𝓝 (0:ℝ)⊓principal (Icc (0:ℝ) 1)
    exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsGT one_pos)).mono fun t ht=>⟨ht.1.le,ht.2.le⟩))
  -- Use only the local right-hand endpoint filter, not global
  -- continuity of the original ideal leaf outside its interval.
  have h0:Tendsto (targetLeaf q P.x) (𝓝[>] (0:ℝ)) (𝓝 (T.H P.p)):=by
    have hC:=((I.diff.continuousOn.continuousAt (R.Dopen.mem_nhds hpR)).tendsto.comp hVlim)
    have hEq:I.G (R.H P.p)=T.H P.p:=by
      have hh:=A.cap P.p P.hp
      change I.G (C.Q (C.H (R.H P.p)))=T.H P.p at hh
      rwa [hQP] at hh
    rw [hEq] at hC
    exact hC.congr' ((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsGT one_pos)).mono fun t ht=>P.physical t ht)
  have hpO:C.H (R.H P.p)∈A.O:=A.capO (mem_image_of_mem _ (mem_image_of_mem _ P.hp))
  have hStart:Tendsto (targetLeaf q P.x) (𝓝[>] (0:ℝ)) (𝓝 ((I.G∘C.Q) (C.H (R.H P.p)))):=by
    rwa [A.cap P.p P.hp]
  obtain ⟨L⟩:=actual_truncated_marked_prefix_lift A.L A.openO A.subO A.injO A.seed hpO P.hx P.hs P.low hStart
  let f:=C.Q∘ L.g
  let g:=fun t:ℝ=>P.v (L.τ*t)
  have hτ:MapsTo (fun t:ℝ=>L.τ*t) Ipar Ipar:=fun t ht=>
    ⟨mul_pos L.τpos ht.1,(mul_lt_mul_of_pos_left ht.2 L.τpos).trans_le
      (by simpa using L.τle.trans P.hs.2.le)⟩
  have fc:ContinuousOn f Ipar:=C.Qdiff.continuousOn.comp L.gd.continuousOn L.gm
  have gc:ContinuousOn g Ipar:=P.vd.continuousOn.comp (by fun_prop) hτ
  have fm:MapsTo f Ipar R.D:=A.maps.comp L.gm
  have gm:MapsTo g Ipar R.D:=P.vm.comp (hτ.mono_right Ioo_subset_Icc_self)
  have he:∀t∈Ipar,I.G (f t)=I.G (g t):=by
    intro t ht
    exact (L.physical t ht).trans ((P.physical _ (hτ ht)).symm)
  have f0:Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (R.H P.p)):=by
    rw [←hQP]
    exact (C.Qdiff.continuousOn.continuousAt (C.Dopen.mem_nhds hpC)).tendsto.comp L.start
  have hτlo:Tendsto (fun t:ℝ=>L.τ*t) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hc : Continuous (fun t:ℝ => L.τ*t) := by fun_prop
      simpa only [mul_zero] using (hc.tendsto 0).mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos L.τpos ht
  have g0:Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (R.H P.p)):=hVlim.comp hτlo
  obtain ⟨O,hOo,hPO,hI⟩:=actual_regular_near_injection R.Dopen I.diff I.regular _ hpR
  obtain ⟨t₀,ht₀,hf,hg⟩:=((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsGT (one_pos : (0:ℝ) < 1))).and ((f0.eventually (hOo.mem_nhds hPO)).and
    (g0.eventually (hOo.mem_nhds hPO)))).exists
  have hEq:∀t∈Ipar,f t=g t:=local_lift_eq (convex_Ioo (0:ℝ) 1).isPreconnected fc gc
    (fun t ht=>actual_regular_near_injection R.Dopen I.diff I.regular _ (fm ht))
    he ht₀ (hI hf hg (he _ ht₀))
  have hRatio:0<L.τ/P.s:=div_pos L.τpos P.hs.1
  have hRatio1:L.τ/P.s≤1:=(div_le_one P.hs.1).2 L.τle
  have htRatio:MapsTo (fun t:ℝ=>0+t*(L.τ/P.s)) Ipar Ipar:=by
    intro t ht
    simp only [zero_add]
    exact ⟨mul_pos ht.1 hRatio,(mul_lt_mul_of_pos_right ht.2 hRatio).trans_le (by simpa using hRatio1)⟩
  obtain ⟨sd,hSub⟩:=GeneralMultibrot.ActualAffineSmoothSubcurve.actual_affine_smooth_subcurve
    P.prefixDiff hRatio.ne' htRatio
  have hE:EqOn (fun t:ℝ=>P.prefix (0+t*(L.τ/P.s))) f Ipar:=by
    intro t ht
    rw [hEq t ht]
    unfold SelectedLaggedPrefix.prefix g
    congr 1
    field_simp [P.hs.1.ne'] <;> ring
  rw [smoothCurve_eqOn (hf:=fc) hE] at hSub
  refine ⟨⟨L,hEq,hSub,?_⟩⟩
  intro hτs hz hLim
  have hf1:Tendsto f (𝓝[<] (1:ℝ)) (𝓝 (C.Q (L.g 1))):=
    ((C.Qdiff.continuousOn.continuousAt (C.Dopen.mem_nhds hz)).tendsto.comp hLim)
  have hsC:P.s∈Ipar:=P.hs
  have hP1:Tendsto P.v (𝓝 P.s) (𝓝 (P.v P.s)):=
    (P.vd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hsC)).tendsto
  have hg1:Tendsto g (𝓝[<] (1:ℝ)) (𝓝 (P.v P.s)):=by
    apply hP1.comp
    have hc : Continuous (fun t:ℝ => L.τ*t) := by fun_prop
    have ht := (hc.tendsto 1).mono_left (show 𝓝[<] (1:ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)
    rw [mul_one] at ht
    exact ht.mono_right (by rw [hτs])
  exact tendsto_nhds_unique hf1 (hg1.congr' ((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsLT one_pos)).mono fun t ht=>(hEq t ht).symm))

end GeneralMultibrot.ActualDLDoubleSewnPrefixSeed
