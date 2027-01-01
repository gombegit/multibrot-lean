/- Actual uniform marked initial lift of every literal measured
leaf starting at a true inner compact hole, through the genuine
earlier inclusion into the inflated source. The seed is the
physical inverse on one actual common compact collar, NOT an
independent lift chosen per leaf.
Recovery source pending kernel check. -/
module
public import GeneralMultibrot.ActualALRelativeCoarseAtlas
public import GeneralMultibrot.ActualDLInitialCollar

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.ActualDLMaximalInitialLift
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2500000

/-- A relatively open rectangle neighborhood at one lower ideal
foot gives a single uniform initial height for all sufficiently
close real labels. -/
theorem actual_AL_uniform_lower_rectangle_collar {X:ℝ}{x:ℝ}(hx:x∈Ioo 0 X)
    {W:Set ℂ}(hW:W∈𝓝[FoliatedRectangleFlow.Bx X] (x:ℂ)):
    ∃η>0,∃s∈Ioo (0:ℝ) 1,∀x'∈ball x η,∀t∈Ioc 0 s,linePt x' t∈FoliatedRectangleFlow.Bx X∩W:=by
  obtain ⟨ε,hε,hBall⟩:=Metric.mem_nhdsWithin_iff.mp hW
  let η:=min (min x (X-x)) (ε/4)/2
  let s:=min (1/2:ℝ) (ε/4)
  have hη:0<η:=div_pos (lt_min (lt_min hx.1 (sub_pos.mpr hx.2)) (by positivity)) (by norm_num)
  have hs:0<s:=lt_min (by norm_num) (by positivity)
  have hs1:s<1:=(min_le_left _ _).trans_lt (by norm_num)
  refine ⟨η,hη,s,⟨hs,hs1⟩,?_⟩
  intro x' hx' t ht
  have hNear:|x'-x|<η:=by rwa [mem_ball,Real.dist_eq] at hx'
  have hx0:x'<X:=by
    have h1:η≤(X-x)/2:=div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
    linarith [(abs_lt.mp hNear).2]
  have h0:0<x':=by
    have h1:η≤x/2:=div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
    linarith [(abs_lt.mp hNear).1]
  have hZ:linePt x' t∈FoliatedRectangleFlow.Bx X:=by
    change (linePt x' t).re∈Ioo 0 X∧(linePt x' t).im∈Ioo 0 1
    simpa only [linePt_re,linePt_im] using And.intro (show x'∈Ioo 0 X from ⟨h0,hx0⟩) (show t∈Ioo 0 1 from ⟨ht.1,ht.2.trans_lt hs1⟩)
  refine ⟨hZ,hBall ⟨?_,hZ⟩⟩
  rw [mem_ball,dist_eq_norm]
  have hA:‖linePt x' t-(x:ℂ)‖≤|x'-x|+t:=by
    change ‖(x':ℂ)+(t:ℂ)*I-(x:ℂ)‖≤_
    rw [show (x':ℂ)+(t:ℂ)*I-(x:ℂ)=((x'-x:ℝ):ℂ)+(t:ℂ)*I by push_cast;ring]
    exact (norm_add_le _ _).trans_eq (by rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht.1.le])
  have hηε:η≤ε/8:=by dsimp [η];linarith [min_le_right (min x (X-x)) (ε/4)]
  have htε:t≤ε/4:=ht.2.trans (min_le_right _ _)
  exact hA.trans_lt (by linarith)

variable {Y Y' K K':Set ℂ}(A:FilledEnd Y K)(B:FilledEnd Y' K')
    (J:NestedInclusion A B)

/-- The actual common low collar has a genuine inverse given by
the original physical H maps. It contains the whole earlier
compact mark. -/
theorem actual_AL_nested_common_initial_collar :
    let O:=A.H '' J.O
    IsOpen O∧O⊆A.D∧InjOn J.G O∧A.H '' K'⊆O∧
      J.G '' O=B.H '' J.O:=by
  intro O
  refine ⟨A.H.isOpenMap _ J.openO,J.AO,?_,image_mono J.KO,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    rw [J.phys _ hx,J.phys _ hy] at he
    exact congrArg A.H (B.H.injective he)
  · rw [image_image]
    exact image_congr (fun x hx=>J.phys x hx)

/-- Literal initial lift of an arbitrary genuine rectangle on the
target, with the actual lower ideal hole F. The input uniform
boundary assertion is the exact full-rectangle endpoint theorem,
not a chosen access point. -/
theorem actual_AL_initial_lift_same_collar {X:ℝ}{q:ℂ→ℂ}{F:Set ℂ}(hF:F⊆K')
    (qd:DifferentiableOn ℂ q (FoliatedRectangleFlow.Bx X))
    (hLo:∀x∈Ioo 0 X,∀O∈𝓝ˢ (B.H '' F),q⁻¹'O∈𝓝[FoliatedRectangleFlow.Bx X] (x:ℂ))
    (hStart:∀x∈Ioo 0 X,∀O∈𝓝ˢ (B.H '' F),∀ᶠ t:ℝ in 𝓝[>] 0,q (linePt x t)∈O):
    ∃L:MarkedInitialLift X q J.G A.D,
      L.L=FoliatedRectangleFlow.Bx X∩q⁻¹'(B.H '' J.O)∧L.seed=(invFunOn J.G (A.H '' J.O))∘q∧
      (∀x∈Ioo 0 X,∃η>0,∃s∈Ioo (0:ℝ) 1,∀x'∈ball x η,∀t∈Ioc 0 s,linePt x' t∈L.L)∧
      (∀x∈Ioo 0 X,∀O∈𝓝ˢ (A.H '' F),∀ᶠ t:ℝ in 𝓝[>] 0,
        linePt x t∈L.Good∧L.endpoint (linePt x t)∈O):=by
  let W:=A.H '' J.O
  obtain ⟨hWo,hWD,hWi,hCa,hWi'⟩:=actual_AL_nested_common_initial_collar A B J
  obtain ⟨L,hL,hSeed⟩:=actual_marked_initial_lift_from_collar A.Dopen qd J.diff J.regular hWo hWD hWi
  have hO:B.H '' J.O∈𝓝ˢ (B.H '' F):=(B.H.isOpenMap _ J.openO).mem_nhdsSet.mpr (image_mono (hF.trans J.KO))
  have hLow(x:ℝ)(hx:x∈Ioo (0:ℝ) X):
      ∃η>0,∃s∈Ioo (0:ℝ) 1,∀x'∈ball x η,∀t∈Ioc 0 s,linePt x' t∈L.L:=by
    rw [hL,hWi']
    exact actual_AL_uniform_lower_rectangle_collar hx (hLo x hx _ hO)
  refine ⟨L,by rw [hL,hWi'],hSeed,hLow,?_⟩
  intro x hx O hO'
  let P:=J.O∩A.H⁻¹' interior O
  have hPo:IsOpen P:=J.openO.inter (isOpen_interior.preimage A.H.continuous)
  have hPF:F⊆P:=fun z hz=>⟨J.KO (hF hz),mem_interior_iff_mem_nhds.mpr (mem_nhdsSet_iff_forall.mp hO' _ (mem_image_of_mem _ hz))⟩
  have hT:B.H '' P∈𝓝ˢ (B.H '' F):=(B.H.isOpenMap _ hPo).mem_nhdsSet.mpr (image_mono hPF)
  obtain ⟨η,hη,s,hs,hLow'⟩:=hLow x hx
  filter_upwards [hStart x hx _ hT,Ioc_mem_nhdsGT hs.1] with t ht hts
  obtain ⟨hG,hGE⟩:=actual_low_seed_endpoint L hx hη hs hLow' hts
  obtain ⟨z,hz,he⟩:=ht
  refine ⟨hG,?_⟩
  rw [hGE,hSeed,Function.comp_apply,←he,←J.phys z hz.1]
  rw [hWi.leftInvOn_invFunOn (mem_image_of_mem _ hz.1)]
  exact interior_subset hz.2

end GeneralMultibrot.ActualALMeasuredSelection
