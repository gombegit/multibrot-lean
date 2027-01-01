/-
Actual external equipotential cut height is irrelevant to the
partition of the filled Julia set by a fixed collection of landed ray
cuts. Radial truncation acts only on a positive-height exterior band,
so no boundary local connectivity or uniform landing is assumed.
-/
module
public import GeneralMultibrot.ActualRationalFibers
public import GeneralMultibrot.RepellingAccessLifts

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped unitInterval
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.DynamicalRays
open GeneralMultibrot.RepellingRayGraph GeneralMultibrot.ActualRationalFibers
open GeneralMultibrot.RepellingAccessibility GeneralMultibrot.RationalRayLanding
namespace GeneralMultibrot.ActualPuzzleHeightIndependence
set_option maxHeartbeats 2600000

/-- The actual degree-d ray-cut open region below a variable positive
height: all marked rays and their endpoints are deleted permanently. -/
def slitRegion {d k:ℕ} (hd:2≤d) (c:ℂ) (u:Fin k→ℂ) (R:ℝ):Set ℂ:=
  {z | greenPotential d c z<R ∧
    (∀i,z≠landingPoint (fun p=>globalChi d hd p.1 p.2) c (u i)) ∧
    (∀ (i:Fin k) (t:ℝ),0<t→z≠rayPt (fun p=>globalChi d hd p.1 p.2) c (u i) t)}

/-- True normalized external phase of a point in the dynamical exterior. -/
def actualExternalPhase {d:ℕ} (hd:2≤d) (c z:ℂ):ℂ:=
  globalPhi d hd c z/(Real.exp (greenPotential d c z):ℂ)

theorem actualExternalPhase_norm {d:ℕ} (hd:2≤d) {c z:ℂ} (hc:c∈multibrotSet d)
    (h:0<greenPotential d c z):‖actualExternalPhase hd c z‖=1:=by
  have hD:(c,z)∈dynamicalDomain d:=by
    change greenPotential d c 0<greenPotential d c z
    rwa [greenPotential_zero_of_mem hd hc]
  have he:‖globalPhi d hd c z‖=Real.exp (greenPotential d c z):=(globalChart d hd).phi_norm _ hD
  rw [actualExternalPhase,norm_div,he,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,div_self (Real.exp_pos _).ne']

theorem actualExternalPhase_recovers {d:ℕ} (hd:2≤d) {c z:ℂ} (hc:c∈multibrotSet d)
    (h:0<greenPotential d c z):
    rayPt (fun p=>globalChi d hd p.1 p.2) c (actualExternalPhase hd c z) (greenPotential d c z)=z:=by
  have hD:(c,z)∈dynamicalDomain d:=by
    change greenPotential d c 0<greenPotential d c z
    rwa [greenPotential_zero_of_mem hd hc]
  have he:(Real.exp (greenPotential d c z):ℂ)*actualExternalPhase hd c z=globalPhi d hd c z:=by
    unfold actualExternalPhase
    field_simp
  rw [rayPt,he]
  exact (globalChart d hd).chi_phi _ hD

theorem actualExternalPhase_ray {d:ℕ} (hd:2≤d) {c v:ℂ} (hc:c∈multibrotSet d)
    (hv:‖v‖=1) {t:ℝ} (ht:0<t):
    actualExternalPhase hd c (rayPt (fun p=>globalChi d hd p.1 p.2) c v t)=v:=by
  rw [actualExternalPhase,ray_phi hd (globalChart d hd) hc hv ht,ray_green hd (globalChart d hd) hc hv ht]
  field_simp

/-- A genuine radial retraction of the high dynamical exterior to
height h, identical below h including all of the filled Julia set. -/
theorem exists_actual_radial_cut {d:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈multibrotSet d) {h:ℝ} (hh:0<h):
    ∃F:ℂ→ℂ,Continuous F∧(∀z,greenPotential d c z≤h→F z=z)∧
      ∀z,h≤greenPotential d c z→F z=rayPt (fun p=>globalChi d hd p.1 p.2) c (actualExternalPhase hd c z) h:=by
  classical
  let g:=greenPotential d c
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  let φ:=fun p:ℂ × ℂ=>globalPhi d hd p.1 p.2
  let C:=globalChart d hd
  let A: Set ℂ:={z|g z≤h}
  let B: Set ℂ:={z|h≤g z}
  let f:=fun z=>rayPt χ c (actualExternalPhase hd c z) h
  let F:=A.piecewise id f
  have hg:Continuous g:=(continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  have hA:IsClosed A:=isClosed_le hg continuous_const
  have hB:IsClosed B:=isClosed_le continuous_const hg
  have hPair:ContinuousOn (fun z:ℂ=>(c,z)) B:=(continuous_const.prodMk continuous_id).continuousOn
  have hφc:ContinuousOn (fun z=>globalPhi d hd c z) B:=C.phi_cont.comp hPair (fun z hz=>by
    change greenPotential d c 0<g z
    rw [greenPotential_zero_of_mem hd hc]
    exact hh.trans_le hz)
  have hpC:ContinuousOn (actualExternalPhase hd c) B:=hφc.div
    (continuous_ofReal.comp (Real.continuous_exp.comp hg)).continuousOn (fun z hz=>ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  have hfC:ContinuousOn f B:=C.chi_cont.comp (continuousOn_const.prodMk
    (continuousOn_const.mul hpC)) (fun z hz=>ray_target hd hc (actualExternalPhase_norm hd hc (hh.trans_le hz)) hh)
  have hfEq(z:ℂ)(hz:g z=h):f z=z:=by
    have he:=actualExternalPhase_recovers hd hc (show 0<g z by rwa [hz])
    change rayPt χ c (actualExternalPhase hd c z) (g z)=z at he
    rwa [hz] at he
  have hCB:closure Aᶜ⊆B:=closure_minimal (fun z hz=>by
    change ¬g z≤h at hz
    change h≤g z
    exact (lt_of_not_ge hz).le) hB
  have hAC:Continuous F:=by
    apply continuous_piecewise
    · intro z hz
      have hza:z∈A:=by
        have he:=frontier_subset_closure hz
        rwa [hA.closure_eq] at he
      have hzb:z∈B:=hCB (frontier_subset_closure (by rw [frontier_compl];exact hz : z∈frontier Aᶜ))
      exact (hfEq z (le_antisymm hza hzb)).symm
    · rw [hA.closure_eq];exact continuous_id.continuousOn
    · exact hfC.mono hCB
  refine ⟨F,hAC,fun z hz=>piecewise_eq_of_mem A id f hz,?_⟩
  intro z hz
  change h≤g z at hz
  change A.piecewise id f z=f z
  by_cases hzA:z∈A
  · rw [piecewise_eq_of_mem A id f hzA]
    exact (hfEq z (le_antisymm hzA hz)).symm
  · exact piecewise_eq_of_notMem A id f hzA

/-- If two points belong to the connected slit component of a cut
and lie below half of a second height, genuine radial truncation
preserves their connection in the second slit component. -/
theorem actual_slit_component_transfer_below_half {d k:ℕ} (hd:2≤d)
    {c:ℂ} (hc:c∈multibrotSet d) {u:Fin k→ℂ} (hu:∀i,‖u i‖=1)
    (hLand:∀i,landingPoint (fun p=>globalChi d hd p.1 p.2) c (u i)∈filledJuliaSet d c)
    {x y:ℂ} {A B:ℝ} (hB:0<B) (hx:greenPotential d c x≤B/2)
    (hy:greenPotential d c y≤B/2)
    (h:y∈connectedComponentIn (slitRegion hd c u A) x):
    y∈connectedComponentIn (slitRegion hd c u B) x:=by
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  let G:=greenPotential d c
  let C:=connectedComponentIn (slitRegion hd c u A) x
  let t:=B/2
  have ht:0<t:=half_pos hB
  obtain ⟨F,hFc,hFid,hFr⟩:=exists_actual_radial_cut hd hc ht
  have hX:x∈C:=mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨y,h⟩)
  have hMap:MapsTo F C (slitRegion hd c u B):=by
    intro z hz
    have hzA: z∈slitRegion hd c u A:=connectedComponentIn_subset _ _ hz
    by_cases hz0:G z≤t
    · rw [hFid z hz0]
      exact ⟨hz0.trans_lt (half_lt_self hB),hzA.2⟩
    · have hgt:t<G z:=lt_of_not_ge hz0
      have hh:=ht.trans hgt
      have hNorm:=actualExternalPhase_norm hd hc hh
      have hFeq:F z=rayPt χ c (actualExternalPhase hd c z) t:=hFr z hgt.le
      rw [hFeq]
      refine ⟨?_,?_,?_⟩
      · rw [ray_green hd (globalChart d hd) hc hNorm ht]
        exact half_lt_self hB
      · intro i he
        exact ray_not_mem_filledJulia hd (globalChart d hd) hc hNorm ht (he.symm ▸ hLand i)
      · intro i r hr he
        have hLevel:=congrArg G he
        change greenPotential d c (rayPt χ c (actualExternalPhase hd c z) t)=greenPotential d c (rayPt χ c (u i) r) at hLevel
        rw [ray_green hd (globalChart d hd) hc hNorm ht,ray_green hd (globalChart d hd) hc (hu i) hr] at hLevel
        have hPhase:=congrArg (actualExternalPhase hd c) he
        rw [actualExternalPhase_ray hd hc hNorm ht,actualExternalPhase_ray hd hc (hu i) hr] at hPhase
        have hEq:=actualExternalPhase_recovers hd hc hh
        rw [hPhase] at hEq
        exact hzA.2.2 i (G z) hh hEq.symm
  have hConn:IsPreconnected (F '' C):=isPreconnected_connectedComponentIn.image _ hFc.continuousOn
  have hxImg:x∈F '' C:=⟨x,hX,hFid x hx⟩
  have hyImg:y∈F '' C:=⟨y,h,hFid y hy⟩
  exact hConn.subset_connectedComponentIn hxImg hMap.image_subset hyImg


/-- True physical slit-region connected components on the filled set
are independent of any positive outer equipotential height. -/
theorem actual_slit_component_equivalent_at_any_height {d k:ℕ} (hd:2≤d)
    {c:ℂ} (hc:c∈multibrotSet d) {u:Fin k→ℂ} (hu:∀i,‖u i‖=1)
    (hLand:∀i,landingPoint (fun p=>globalChi d hd p.1 p.2) c (u i)∈filledJuliaSet d c)
    {x y:ℂ} (hx:x∈filledJuliaSet d c) (hy:y∈filledJuliaSet d c)
    {R S:ℝ} (hR:0<R) (hS:0<S):
    y∈connectedComponentIn (slitRegion hd c u R) x ↔
      y∈connectedComponentIn (slitRegion hd c u S) x:=by
  have hx0:=greenPotential_zero_of_mem_filled hd hx
  have hy0:=greenPotential_zero_of_mem_filled hd hy
  exact ⟨actual_slit_component_transfer_below_half hd hc hu hLand hS (by rw [hx0];positivity) (by rw [hy0];positivity),
    actual_slit_component_transfer_below_half hd hc hu hLand hR (by rw [hx0];positivity) (by rw [hy0];positivity)⟩

/-- Actual variable-height ray graph, with true equipotential and
closed marked physical ray segments. -/
def heightGraphPoint {k:ℕ} (χ:ℂ × ℂ→ℂ) (u:Fin k→ℂ) (c:ℂ) (R:ℝ):RayGraphIndex k→ℂ
  | Sum.inl w=>rayPt χ c w R
  | Sum.inr a=>if (a.2:ℝ)=0 then landingPoint χ c (u a.1)
                else rayPt χ c (u a.1) (R*a.2)

def heightGraph {k:ℕ} (χ:ℂ × ℂ→ℂ) (u:Fin k→ℂ) (c:ℂ) (R:ℝ):Set ℂ:=range (heightGraphPoint χ u c R)

theorem heightGraph_one {k:ℕ} (χ:ℂ × ℂ→ℂ) (u:Fin k→ℂ) (c:ℂ):
    heightGraph χ u c 1=canonicalGraph χ u c:=by
  unfold heightGraph canonicalGraph
  congr 1
  funext a
  cases a with
  | inl w=>rfl
  | inr a=>simp [heightGraphPoint,canonicalGraphPoint]

/-- Interior complement of the variable-height actual finite ray
 graph is precisely the true slit region. -/
theorem slit_eq_underLevel_compl_graph {d k:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈multibrotSet d)
    {u:Fin k→ℂ} (hu:∀i,‖u i‖=1) {R:ℝ} (hR:0<R):
    slitRegion hd c u R={z|greenPotential d c z<R}∩
      (heightGraph (fun p=>globalChi d hd p.1 p.2) u c R)ᶜ:=by
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  let C:=globalChart d hd
  ext z
  constructor
  · intro hz
    refine ⟨hz.1,?_⟩
    rintro ⟨a,rfl⟩
    cases a with
    | inl w=>
      have h:=ray_green hd C hc (show ‖(w:ℂ)‖=1 by simpa [Metric.mem_sphere,dist_eq_norm] using w.2) hR
      exact hz.1.ne h
    | inr a=>
      change heightGraphPoint χ u c R (Sum.inr a) ∈ slitRegion hd c u R at hz
      by_cases H:(a.2:ℝ)=0
      · simp only [heightGraphPoint,H,if_true] at hz
        exact hz.2.1 a.1 rfl
      · have ht:0<R*(a.2:ℝ):=mul_pos hR (lt_of_le_of_ne a.2.2.1 (Ne.symm H))
        simp only [heightGraphPoint,H,if_false] at hz
        exact hz.2.2 a.1 _ ht rfl
  · intro hz
    refine ⟨hz.1,?_,?_⟩
    · intro i h
      apply hz.2
      refine ⟨Sum.inr (i,⟨0,by simp⟩),?_⟩
      simpa [heightGraphPoint] using h.symm
    · intro i t ht he
      have heG:greenPotential d c z=t:=by rw [he,ray_green hd C hc (hu i) ht]
      have htR:t<R:=heG ▸ hz.1
      have hh:0<t/R:=div_pos ht hR
      have h1:t/R≤1:=(div_le_one hR).mpr htR.le
      apply hz.2
      refine ⟨Sum.inr (i,⟨t/R,⟨hh.le,h1⟩⟩),?_⟩
      change (if t/R=0 then landingPoint χ c (u i) else rayPt χ c (u i) (R*(t/R)))=z
      rw [if_neg hh.ne',show R*(t/R)=t by field_simp]
      exact he.symm

/-- Every true bounded-inside component of the finite ray graph is
exactly the component of the corresponding slit region. -/
theorem actual_height_graph_component_eq_slit {d k:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈multibrotSet d)
    {u:Fin k→ℂ} (hu:∀i,‖u i‖=1) {R:ℝ} (hR:0<R) {x:ℂ}
    (hx:x∈slitRegion hd c u R):
    connectedComponentIn (heightGraph (fun p=>globalChi d hd p.1 p.2) u c R)ᶜ x=
      connectedComponentIn (slitRegion hd c u R) x:=by
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  let G:=heightGraph χ u c R
  let D:=connectedComponentIn Gᶜ x
  have hS:=slit_eq_underLevel_compl_graph hd hc hu hR
  have hxG:x∈Gᶜ:=(hS ▸ hx).2
  have hxD:x∈D:=mem_connectedComponentIn hxG
  have hDConn:IsPreconnected D:=isPreconnected_connectedComponentIn
  have hDsub:D⊆Gᶜ:=connectedComponentIn_subset _ _
  have hGcont:Continuous (greenPotential d c):=(continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  have hDlow:∀z∈D,greenPotential d c z<R:=by
    intro z hz
    by_contra! hh
    obtain ⟨w,hwD,hwR⟩:=hDConn.intermediate_value hxD hz hGcont.continuousOn ⟨hx.1.le,hh⟩
    have hwp:0<greenPotential d c w:=by rwa [hwR]
    obtain ⟨s,hs,he⟩:=exists_log_ray_of_green_pos hd (globalChart d hd) hc hwp
    rw [logRay_real,Real.exp_log hwp,hwR] at he
    exact (hDsub hwD) ⟨Sum.inl ⟨s,by simpa [Metric.mem_sphere,dist_eq_norm] using hs⟩,he⟩
  have hDS:D⊆slitRegion hd c u R:=by rw [hS];exact fun z hz=>⟨hDlow z hz,hDsub hz⟩
  apply subset_antisymm
  · exact hDConn.subset_connectedComponentIn hxD hDS
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hx)
      ((connectedComponentIn_subset _ _).trans (by rw [hS];exact inter_subset_right))

end GeneralMultibrot.ActualPuzzleHeightIndependence
