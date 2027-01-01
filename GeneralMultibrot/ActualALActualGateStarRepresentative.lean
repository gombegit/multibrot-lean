/- The standard gate representative in the original physical Phase-A
star. The chosen horizontal lives in the FULL (outer + inner) marked
system; the vertical standard-line comparisons therefore use the
actual same outer end rather than an unrelated inner-only cover.
Actual collar completion retains the literal requested whole arc.
Recovered source pending fresh verification. -/
module
public import GeneralMultibrot.ActualALActualGateAllLinesMiddle
public import GeneralMultibrot.ActualALStandardGateArcComparison
public import GeneralMultibrot.ActualPhaseAProperStarRepresentative

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAFlowerAnnulus
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualCutCellSetup GeneralMultibrot.ActualPhaseAStarDiskSetup GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualPhaseAStandardCutLines GeneralMultibrot.ActualPhaseARingCutCompatibility
open GeneralMultibrot.ActualPhaseACutCellLowerTail GeneralMultibrot.CanonicalActualAvoidingClassCompletion
open GeneralMultibrot.ActualPhaseAStarPathClassification GeneralMultibrot.CanonicalActualProperClassHomotopy
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 5200000

theorem actual_AL_gate_star_representative {d p q:ℕ}(hd:2≤d)(hq:2≤q){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){H:ℝ}(hH:0<H){X:Set ℂ}
    (Lold:LittleReturn d c p)(Lnew:LittleReturn d c (p*q))(O:ReturnGeom Lold)(G:ReturnGeom Lnew)
    (St:CellSystem hd c H Lold X)
    (N:CellSystem hd c H Lnew (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill Lnew⊆littleFill Lold)
    (B:∀i:Fin p,CutCell hd c X (cell d hd c X H (St.sample i)) (actualFlower Lnew i) H)
    (M:MarkedSystem {z|greenPotential d c z<H} (actualFlower Lnew))
    (a:Arc M.P M.h){i₀ i₁:Fin p}(he:a.e=some i₀)(hf:a.f=some i₁)
    (β₀:ProperIdealPath (M.h a.e) 0 (M.h a.e) univ a.J)
    (hEach:∀(i:Fin p)(j:Fin (B i).m),
      ∃D E:Arc M.P M.h,D.Eqv E∧D.f=none∧D.e≠none∧
      ∃α:ProperIdealPath (M.h D.e) 0 (M.h D.e) univ D.J,
      ∃β:ProperIdealPath (M.h E.e) 0 (M.h E.e) univ E.J,
      (M.P D.e∘α.path) '' Ioo (0:I) 1=(B i).R '' cutStrip (B i).h ((B i).r j)∧
      InjOn (M.P E.e∘β.path) (Ioo (0:I) 1)∧
      Disjoint ((M.P a.e∘β₀.path) '' Ioo (0:I) 1) ((M.P E.e∘β.path) '' Ioo (0:I) 1)):
    ∃ζ:ProperIdealPath (M.h a.e) 0 (M.h a.e) univ a.J,∃ξ:C(I,ℂ),
      ξ 0∈actualFlower Lnew i₀∧ξ 1∈actualFlower Lnew i₁∧
      (∀t∈Ioo (0:I) 1,M.P a.e (ζ.path t)=ξ t)∧
      ∃!x:↥X,(∀t∈Ioo (0:I) 1,ξ t∈actualStarDisk St B x)∧
        (∃k:Fin (B i₀).m,((B i₀).b k:ℂ)=x.1)∧(∃k:Fin (B i₁).m,((B i₁).b k:ℂ)=x.1):=by
  classical
  let Y:=flowerComplement Lnew H
  have hYeq:Y=CanonicalCoreArea.physicalDomain {z|greenPotential d c z<H} (actualFlower Lnew):=by
    ext z
    simp only [Y,flowerComplement,outer,CanonicalCoreArea.physicalDomain,Set.mem_sdiff,
      Set.mem_compl_iff,Set.mem_ofPred_eq,not_le]
  have SysY:=M.S
  rw [←hYeq] at SysY
  let Ω:=fun i:Fin p=>cell d hd c X H (St.sample i)
  let K:=fun i:Fin p=>actualFlower Lnew i
  let J:=Σi:Fin p,Fin (B i).m
  let C:=fun a:J=>(B a.1).R '' cutStrip (B a.1).h ((B a.1).r a.2)
  let D:=(obstacle (Lnew:=Lnew) St B)ᶜ
  have hGeo:=actual_state_next_flowers hd hq hc hy hH Lold Lnew O G St N hSub
  have hKc(i:Fin p):IsClosed (K i):=(hGeo i).1.isClosed
  have hΩo(i:Fin p):IsOpen (Ω i):=(St.jordan i).isOpen
  have hΩb(i:Fin p):Bornology.IsBounded (Ω i):=(St.jordan i).isBounded
  have hOuter:IsClosed (outer d c H):=isClosed_le continuous_const ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id))
  have hY:IsOpen Y:=hOuter.isOpen_compl.sdiff (isClosed_iUnion_of_finite hKc)
  obtain ⟨ℓ,hℓ,hRange,hDis,hAll⟩:=actual_state_complete_standard_lines hd hq hc hy hH Lold Lnew O G St N hSub B
  have hCompat:=actual_state_ring_cut_compatibility hd hq hc hy hH Lold Lnew O G St N hSub B
  have hRange'(a:J):(Subtype.val:Y→ℂ) '' range (ℓ a)=C a:=hRange a
  have hLine(z:Y):z∈⋃a:J,range (ℓ a)↔(z:ℂ)∈⋃a:J,C a:=by
    constructor
    · intro h;obtain ⟨a,ha⟩:=mem_iUnion.1 h
      exact mem_iUnion.2 ⟨a,hRange' a ▸ mem_image_of_mem _ ha⟩
    · intro h;obtain ⟨a,ha⟩:=mem_iUnion.1 h
      obtain ⟨v,hv,he⟩:=(hRange' a).symm ▸ ha
      exact mem_iUnion.2 ⟨a,(Subtype.ext he) ▸ hv⟩
  have hRingClear(i:Fin p):∀z∈(Ω i\K i)\⋃j:Fin (B i).m,C ⟨i,j⟩,z∈D:=by
    intro z hz hobs
    let v:Y:=⟨z,(hCompat i).1 hz.1⟩
    have h:(v:ℂ)∈obstacle (Lnew:=Lnew) St B:=hobs
    have hl:v∈⋃a:J,range (ℓ a):=hAll.symm ▸ h
    exact hz.2 (((hCompat i).2 z hz.1).mp ((hLine v).mp hl))
  let U₀:UniversalEnd Y (𝓝ˢ (K i₀)) (M.θ i₀) (M.P a.e) (M.h a.e):=by rw [hYeq,he];exact M.Uend i₀
  let U₁:UniversalEnd Y (𝓝ˢ (K i₁)) (M.θ i₁) (M.P a.f) (M.h a.f):=by rw [hYeq,hf];exact M.Uend i₁
  obtain ⟨E₀,r₀,τ₀,hr₀,hr₀h,hτ₀,hτ₀h,_,hCov₀⟩:=actual_cutcell_global_lower_band (B i₀) (hΩo i₀) (hKc i₀) U₀ (hCompat i₀).1
  obtain ⟨E₁,r₁,τ₁,hr₁,hr₁h,hτ₁,hτ₁h,_,hCov₁⟩:=actual_cutcell_global_lower_band (B i₁) (hΩo i₁) (hKc i₁) U₁ (hCompat i₁).1
  have hEach'(j:J):∃D E:Arc M.P M.h,D.Eqv E∧D.f=none∧D.e≠none∧
      ∃α:ProperIdealPath (M.h D.e) 0 (M.h D.e) univ D.J,
      ∃β:ProperIdealPath (M.h E.e) 0 (M.h E.e) univ E.J,
      (M.P D.e∘α.path) '' Ioo (0:I) 1=Subtype.val '' range (ℓ j)∧
      InjOn (M.P E.e∘β.path) (Ioo (0:I) 1)∧
      Disjoint ((M.P a.e∘β₀.path) '' Ioo (0:I) 1) ((M.P E.e∘β.path) '' Ioo (0:I) 1):=by
    obtain ⟨D,E,hEq,hD,hd,α,β,hα,hβ,hDis'⟩:=hEach j.1 j.2
    exact ⟨D,E,hEq,hD,hd,α,β,hα.trans (hRange' j).symm,hβ,hDis'⟩
  obtain ⟨u,hu,v,hv,γ,hγ⟩:=actual_AL_gate_all_lines_middle SysY hY a (out:=none)
    (by rw [he];simp) (by rw [hf];simp) β₀ hτ₀ hτ₀h hτ₁ hτ₁h ℓ hℓ hDis hEach'
  have hγD(t:I):M.P a.e (γ t)∈D:=by
    have hh:=hγ t
    rw [hAll] at hh
    exact hh
  have hEndsU:M.P a.e u∉⋃a:J,C a:=by
    have hs:γ 0=u:=γ.source
    exact fun h=>hγ 0 (by rw [hs];exact (hLine _).mpr h)
  have hEndsV:M.P a.e v∉⋃a:J,C a:=by
    have hs:γ 1=v:=γ.target
    exact fun h=>hγ 1 (by rw [hs];exact (hLine _).mpr h)
  obtain ⟨z,hz,he₀⟩:=hCov₀ hu
  obtain ⟨w,hw,hf₀⟩:=hCov₁ hv
  have hzS:z∈S (B i₀).h:=⟨hz.1,hz.2.trans hr₀h⟩
  have hwS:w∈S (B i₁).h:=⟨hw.1,hw.2.trans hr₁h⟩
  have hPe:M.P a.e u=(B i₀).R (-Complex.I*z):=by rw [←he₀];exact E₀.c _ hzS
  have hPf:M.P a.f (a.T v)=(B i₁).R (-Complex.I*w):=by rw [←hf₀];exact E₁.c _ hwS
  have hzFree:(B i₀).R (-Complex.I*z)∉⋃i:Fin (B i₀).m,(B i₀).R '' cutStrip (B i₀).h ((B i₀).r i):=by
    intro h;obtain ⟨i,hi⟩:=mem_iUnion.1 h
    exact hEndsU (mem_iUnion.2 ⟨⟨i₀,i⟩,hPe.symm ▸ hi⟩)
  have hwFree:(B i₁).R (-Complex.I*w)∉⋃i:Fin (B i₁).m,(B i₁).R '' cutStrip (B i₁).h ((B i₁).r i):=by
    intro h;obtain ⟨i,hi⟩:=mem_iUnion.1 h
    have heq:= (a.L.c v v.2).symm.trans hPf
    exact hEndsV (mem_iUnion.2 ⟨⟨i₁,i⟩,heq.symm ▸ hi⟩)
  obtain ⟨x,p₀,hp₀,α,αP,hα⟩:=actual_cutcell_global_lower_tail (B i₀) (hΩo i₀) (hΩb i₀) (hKc i₀) E₀ hzS hzFree
  obtain ⟨y,p₁,hp₁,β,βP,hβ⟩:=actual_cutcell_global_lower_tail (B i₁) (hΩo i₁) (hΩb i₁) (hKc i₁) E₁ hwS hwFree
  let α':Path (E₀.k x:ℂ) u.1:=α.cast rfl he₀.symm
  let αP':Path p₀ (M.P a.e u):=αP.cast rfl hPe
  let β':Path (E₁.k y:ℂ) (a.T v):=β.cast rfl hf₀.symm
  let βP':Path p₁ (M.P a.f (a.T v)):=βP.cast rfl hPf
  have hα'(t:I)(ht:0<t):α' t∈S (M.h a.e)∧αP' t∈D∧M.P a.e (α' t)=αP' t:=
    ⟨(hα t ht).1,hRingClear i₀ _ (hα t ht).2.1,(hα t ht).2.2⟩
  have hβ'(t:I)(ht:0<t):β' t∈S (M.h a.f)∧βP' t∈D∧M.P a.f (β' t)=βP' t:=
    ⟨(hβ t ht).1,hRingClear i₁ _ (hβ t ht).2.1,(hβ t ht).2.2⟩
  obtain ⟨ζ,ξ,hξ⟩:=actual_avoiding_class_completion M.S a γ hγD α' αP' hα' β' βP' hβ'
  have h0:ξ 0∈K i₀:=by rw [ξ.source];exact hp₀
  have h1:ξ 1∈K i₁:=by rw [ξ.target];exact hp₁
  refine ⟨ζ,ξ.toContinuousMap,h0,h1,fun t ht=>(hξ t ht).2,?_⟩
  exact actual_cut_avoiding_path_one_star hd hq hc hy hH Lold Lnew O G St N hSub B ξ.toContinuousMap h0 h1 (fun t ht=>(hξ t ht).1)

end GeneralMultibrot.ActualALMeasuredSelection
