/-
Private general-degree Multibrot AL6.6/S1 base geometry. Every
genuine canonical horizontal flower class that admits a proper
individual avoiding representative for EACH physical standard
cut admits a continuously landed proper representative in one
actual star disk. The construction uses true radial cut lines,
exact actual annular low collar images, simultaneous covering
avoidance, and the identical marked far line. No global LC or
assumed postulated star-class realization is used.
-/
module
public import GeneralMultibrot.ActualPhaseARingCutCompatibility
public import GeneralMultibrot.ActualPhaseACutCellLowerTail
public import GeneralMultibrot.CanonicalActualAvoidingClassCompletion
public import GeneralMultibrot.ActualPhaseAStarPathClassification

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAFlowerAnnulus
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualCutCellSetup GeneralMultibrot.ActualPhaseAStarDiskSetup GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualPhaseAStandardCutLines GeneralMultibrot.ActualPhaseARingCutCompatibility
open GeneralMultibrot.ActualPhaseACutCellLowerTail GeneralMultibrot.CanonicalActualProperSimultaneousMiddle
open GeneralMultibrot.CanonicalActualAvoidingClassCompletion GeneralMultibrot.ActualPhaseAStarPathClassification
open GeneralMultibrot.CanonicalActualProperClassHomotopy
noncomputable section
namespace GeneralMultibrot.ActualPhaseAProperStarRepresentative
set_option maxHeartbeats 3500000

/-- Actual simultaneous individual avoidance gives the required
physical representative on the SAME canonical whole flower arc. -/
theorem actual_state_individual_avoidance_star_representative {d p q:ℕ}(hd:2≤d)(hq:2≤q){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){H:ℝ}(hH:0<H){X:Set ℂ}
    (Lold:LittleReturn d c p)(Lnew:LittleReturn d c (p*q))(O:ReturnGeom Lold)(G:ReturnGeom Lnew)
    (St:CellSystem hd c H Lold X)
    (N:CellSystem hd c H Lnew (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill Lnew⊆littleFill Lold)
    (B:∀i:Fin p,CutCell hd c X (cell d hd c X H (St.sample i)) (actualFlower Lnew i) H)
    {P θ:Fin p→ℂ→ℂ}{h:Fin p→ℝ}
    (HS:Sys (flowerComplement Lnew H) (fun i=>𝓝ˢ (actualFlower Lnew i)) P h)
    (U:∀i,UniversalEnd (flowerComplement Lnew H) (𝓝ˢ (actualFlower Lnew i)) (θ i) (P i) (h i))
    (a:Arc P h)
    (hEach:∀(i:Fin p)(j:Fin (B i).m),∃β:ProperIdealPath (h a.e) 0 (h a.e) univ a.J,
      ∀t∈Ioo (0:I) 1,P a.e (β.path t)∉(B i).R '' cutStrip (B i).h ((B i).r j)):
    ∃ζ:ProperIdealPath (h a.e) 0 (h a.e) univ a.J,∃ξ:C(I,ℂ),
      ξ 0∈actualFlower Lnew a.e∧ξ 1∈actualFlower Lnew a.f∧
      (∀t∈Ioo (0:I) 1,P a.e (ζ.path t)=ξ t)∧
      ∃!x:↥X,(∀t∈Ioo (0:I) 1,ξ t∈actualStarDisk St B x)∧
        (∃k:Fin (B a.e).m,((B a.e).b k:ℂ)=x.1)∧(∃k:Fin (B a.f).m,((B a.f).b k:ℂ)=x.1):=by
  classical
  let Y:=flowerComplement Lnew H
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
  obtain ⟨E₀,r₀,τ₀,hr₀,hr₀h,hτ₀,hτ₀h,_,hCov₀⟩:=actual_cutcell_global_lower_band (B a.e) (hΩo a.e) (hKc a.e) (U a.e) (hCompat a.e).1
  obtain ⟨E₁,r₁,τ₁,hr₁,hr₁h,hτ₁,hτ₁h,_,hCov₁⟩:=actual_cutcell_global_lower_band (B a.f) (hΩo a.f) (hKc a.f) (U a.f) (hCompat a.f).1
  have hEach'(j:J):∃β:ProperIdealPath (h a.e) 0 (h a.e) univ a.J,
      ∀(t:I)(ht:t∈Ioo (0:I) 1),((HS.af a.e).maps.restrict:S (h a.e)→Y) ⟨β.path t,β.interior t ht⟩∉range (ℓ j):=by
    obtain ⟨β,hβ⟩:=hEach j.1 j.2
    refine ⟨β,fun t ht h=>?_⟩
    exact hβ t ht (hRange j ▸ mem_image_of_mem _ h)
  obtain ⟨u,hu,v,hv,γ,hγ⟩:=actual_proper_arc_simultaneous_middle HS hY a hτ₀ hτ₀h hτ₁ hτ₁h ℓ hℓ hDis hEach'
  have hγD(t:I):P a.e (γ t)∈D:=fun h=>hγ t (hAll.symm ▸ h)
  have hEndsU:P a.e u∉⋃a:J,C a:=by
    have hs:γ 0=u:=γ.source
    exact fun h=>hγ 0 (by rw [hs];exact (hLine _).mpr h)
  have hEndsV:P a.e v∉⋃a:J,C a:=by
    have hs:γ 1=v:=γ.target
    exact fun h=>hγ 1 (by rw [hs];exact (hLine _).mpr h)
  obtain ⟨z,hz,he⟩:=hCov₀ hu
  obtain ⟨w,hw,hf⟩:=hCov₁ hv
  have hzS:z∈S (B a.e).h:=⟨hz.1,hz.2.trans hr₀h⟩
  have hwS:w∈S (B a.f).h:=⟨hw.1,hw.2.trans hr₁h⟩
  have hPe:P a.e u=(B a.e).R (-Complex.I*z):=by rw [←he];exact E₀.c _ hzS
  have hPf:P a.f (a.T v)=(B a.f).R (-Complex.I*w):=by rw [←hf];exact E₁.c _ hwS
  have hzFree:(B a.e).R (-Complex.I*z)∉⋃i:Fin (B a.e).m,(B a.e).R '' cutStrip (B a.e).h ((B a.e).r i):=by
    intro h;obtain ⟨i,hi⟩:=mem_iUnion.1 h
    exact hEndsU (mem_iUnion.2 ⟨⟨a.e,i⟩,hPe.symm ▸ hi⟩)
  have hwFree:(B a.f).R (-Complex.I*w)∉⋃i:Fin (B a.f).m,(B a.f).R '' cutStrip (B a.f).h ((B a.f).r i):=by
    intro h;obtain ⟨i,hi⟩:=mem_iUnion.1 h
    have heq:= (a.L.c v v.2).symm.trans hPf
    exact hEndsV (mem_iUnion.2 ⟨⟨a.f,i⟩,heq.symm ▸ hi⟩)
  obtain ⟨x,p₀,hp₀,α,αP,hα⟩:=actual_cutcell_global_lower_tail (B a.e) (hΩo a.e) (hΩb a.e) (hKc a.e) E₀ hzS hzFree
  obtain ⟨y,p₁,hp₁,β,βP,hβ⟩:=actual_cutcell_global_lower_tail (B a.f) (hΩo a.f) (hΩb a.f) (hKc a.f) E₁ hwS hwFree
  let α':Path (E₀.k x:ℂ) u.1:=α.cast rfl he.symm
  let αP':Path p₀ (P a.e u):=αP.cast rfl hPe
  let β':Path (E₁.k y:ℂ) (a.T v):=β.cast rfl hf.symm
  let βP':Path p₁ (P a.f (a.T v)):=βP.cast rfl hPf
  have hα'(t:I)(ht:0<t):α' t∈S (h a.e)∧αP' t∈D∧P a.e (α' t)=αP' t:=
    ⟨(hα t ht).1,hRingClear a.e _ (hα t ht).2.1,(hα t ht).2.2⟩
  have hβ'(t:I)(ht:0<t):β' t∈S (h a.f)∧βP' t∈D∧P a.f (β' t)=βP' t:=
    ⟨(hβ t ht).1,hRingClear a.f _ (hβ t ht).2.1,(hβ t ht).2.2⟩
  obtain ⟨ζ,ξ,hξ⟩:=actual_avoiding_class_completion HS a γ hγD α' αP' hα' β' βP' hβ'
  have h0:ξ 0∈K a.e:=by rw [ξ.source];exact hp₀
  have h1:ξ 1∈K a.f:=by rw [ξ.target];exact hp₁
  refine ⟨ζ,ξ.toContinuousMap,h0,h1,fun t ht=>(hξ t ht).2,?_⟩
  exact actual_cut_avoiding_path_one_star hd hq hc hy hH Lold Lnew O G St N hSub B ξ.toContinuousMap h0 h1 (fun t ht=>(hξ t ht).1)

end GeneralMultibrot.ActualPhaseAProperStarRepresentative
