/- The source-correct Step3 inner crossing budget for the actual
periodic marked tower. All old inverse holes in the original
physical plane are enumerated, each contains a true refined
inverse point, and the original refined peripheral annulus
is the specified genuine inverse component. The bound uses
the actual RELATIVE marked sewn degree e, not d^t. -/
module
public import GeneralMultibrot.ActualDLTrueOtherIslandBudget
public import GeneralMultibrot.ActualDLPrescribedRefinedPreimageEnd
@[expose] public section
noncomputable section
open Set Function Topology Complex MeasureTheory Bornology
open scoped ENNReal
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualDLTrueOtherIslandBudget GeneralMultibrot.ActualDLPrescribedRefinedPreimageEnd
open GeneralMultibrot.ActualDLCompleteRefinedPreimagePalette GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.UnboundedEquipotentialRiemann
open GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
namespace GeneralMultibrot.ActualDLPeriodicTrueStepThree
set_option maxHeartbeats 3500000
local notation "Ipar" => Ioo (0:ℝ) 1

theorem actual_periodic_true_step_three {d t e p q:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    (B:Fin p→Set ℂ)(B':Fin q→Set ℂ)
    (hB:∀i,IsCompact (B i))(hBc:∀i,IsConnected (B i))(hBf:∀i,IsPreconnected (B i)ᶜ)
    (hBn:∀i,(B i).Nontrivial)(hBd:Pairwise fun i j=>Disjoint (B i) (B j))
    (hB':∀i,IsCompact (B' i))(hB'c:∀i,IsConnected (B' i))(hB'f:∀i,IsPreconnected (B' i)ᶜ)
    (hB'n:∀i,(B' i).Nontrivial)(hB'd:Pairwise fun i j=>Disjoint (B' i) (B' j))
    (hNest:(⋃j,B' j)⊆⋃j,B j)(hMeet:∀i,(B i∩⋃j,B' j).Nonempty)
    {H:ℝ}(hH:0<H)
    (hBV:∀i,B i⊆{z:ℂ|greenPotential d c z<H})
    (hCV:criticalValueSet d c t⊆⋃j,B' j)
    {K:Set ℂ}{i:Fin p}{x:ℂ}
    (hx:((criticalIter d c)^[t]) x∈B i)
    (hK:K=connectedComponentIn (((criticalIter d c)^[t])⁻¹'B i) x)
    (A:FilledEnd (((criticalIter d c)^[t])⁻¹'({z:ℂ|greenPotential d c z<H}\⋃j,B j)) K)
    (D:FilledEnd ({z:ℂ|greenPotential d c z<H}\⋃j,B j) (B i))
    (R:MarkedReturn A D ((criticalIter d c)^[t]) e)
    {ι:Type*}[Fintype ι](P:ι→Set ℂ)(k:ι→Fin q)
    (hP:∀j,IsCompact (P j))(hPc:∀j,IsConnected (P j))
    (hPf:∀j,IsPreconnected (P j)ᶜ)(hPn:∀j,(P j).Nontrivial)
    (hPd:Pairwise fun j l=>Disjoint (P j) (P l))
    (hAll:(⋃j,P j)=K∩((criticalIter d c)^[t])⁻¹'(⋃j,B' j))
    (hComp:∀j,∀z∈P j,P j=connectedComponentIn (((criticalIter d c)^[t])⁻¹'B' (k j)) z)
    (hImage:∀j,((criticalIter d c)^[t]) ''P j=B' (k j))
    (j:ι)(E:FilledEnd ({z:ℂ|greenPotential d c z<H}\⋃l,B' l) (B' (k j)))
    {M:ℝ}(hM:E.h⁻¹≤M):
    width volume (actualOtherIslandFamily A.D (fun j=>A.H ''P j) j)≤ENNReal.ofReal ((e:ℝ)*M):=by
  classical
  let V:={z:ℂ|greenPotential d c z<H}
  let F:ℂ→ℂ:=(criticalIter d c)^[t]
  let U:=F⁻¹'V
  let L:=F⁻¹'(⋃j,B' j)
  have hVg:=actual_green_sublevel_properties hd hc hH
  obtain ⟨hUo,hUs,hUb⟩:=actual_full_preimage_green_cap_geometry (t:=t) hd hc hH
  have hB'V(l:Fin q):B' l⊆V:=(subset_iUnion B' l).trans (hNest.trans (iUnion_subset hBV))
  obtain ⟨m,J,idx,w,hJw,hJ,hJd,hJAll,hLc,hLJ,hJMeet⟩:=
    actual_complete_refined_preimage_palette (t:=t) hd c B B' hB hBc hBf hBn hBd hB' hNest hMeet
  have hJU(l:Fin m):J l⊆U:=by rw[(hJw l).2];exact (connectedComponentIn_subset _ _).trans (preimage_mono (hBV _))
  have hKJ:x∈⋃l,J l:=hJAll.symm ▸ (show F x∈⋃l,B l from mem_iUnion.2 ⟨i,hx⟩)
  obtain ⟨l,hl⟩:=mem_iUnion.1 hKJ
  have hIdx:idx l=i:=by
    by_contra h
    have hFx:x∈F⁻¹'B (idx l):=connectedComponentIn_subset _ _ ((hJw l).2 ▸ hl)
    exact disjoint_left.1 (hBd h) hFx hx
  have hJKe:J l=K:=by
    rw[hK,(hJw l).2,hIdx]
    have hh:x∈connectedComponentIn (F⁻¹'B i) (w l):=by rw[←hIdx,←(hJw l).2];exact hl
    exact connectedComponentIn_eq hh
  have hPU(p:ι):P p⊆K∩L:=hAll ▸ subset_iUnion P p
  have hQ:B' (k j)⊆B i:=by
    rw[←hImage j];rintro z ⟨y,hy,rfl⟩
    exact connectedComponentIn_subset (F⁻¹'B i) x (hK ▸ (hPU j hy).1)
  have hYold:U\⋃l,J l=F⁻¹'(V\⋃l,B l):=by dsimp[U];rw[hJAll]
  have hYnew:U\L=F⁻¹'(V\⋃l,B' l):=rfl
  obtain ⟨a,ha⟩:=(hPn j).nonempty
  have haTarget:F a∈B' (k j):=hImage j ▸ mem_image_of_mem F ha
  obtain ⟨C₀⟩:=actual_prescribed_refined_preimage_end hd c B' hB' hB'c hB'f hB'n hB'd hVg.1 hUb
    hUs.isPathConnected.isConnected.isPreconnected hB'V haTarget
  let C:FilledEnd (U\L) (P j):=by rw[hYnew,hComp j a ha];exact C₀
  have hCVold:Disjoint (V\⋃l,B l) (criticalValueSet d c t):=by
    rw[disjoint_left];exact fun z hz hc=>hz.2 (hNest (hCV hc))
  have hCVnew:Disjoint (V\⋃l,B' l) (criticalValueSet d c t):=by
    rw[disjoint_left];exact fun z hz hc=>hz.2 (hCV hc)
  let M₀:MapsTo F (U\L) (V\⋃l,B' l):=fun z hz=>hz
  have hFn:∀z∈U\L,deriv F z≠0:=fun z hz=>iterate_deriv_ne_zero hd c t (fun he=>hCVnew.le_bot ⟨M₀ hz,he⟩)
  have hCov:IsCoveringMap M₀.restrict:=
    ((iterate_isCoveringMapOn hd c t).mono (fun z hz he=>hCVnew.le_bot ⟨hz,he⟩)).isCoveringMap_restrictPreimage
  have hFcap:MapsTo F (P j) (B' (k j)):=fun z hz=>hImage j ▸ mem_image_of_mem F hz
  -- Rewriting the genuine old cap and full old exterior changes
  -- no selected chart, mark or return.
  revert R
  revert A
  rw[←hYold,←hJKe]
  intro A R
  exact actual_true_other_island_sewn_budget hd c l hUo hUs hUb hLc hLJ
    (fun j=>(hJ j).1) (fun j=>(hJ j).2.1) (fun j=>(hJ j).2.2.1) (fun j=>(hJ j).2.2.2)
    hJU hJd hJMeet A D R P hP (fun j=>(hPc j).isPreconnected) hPf hPn hPd
    (hAll.trans (congrArg (fun K=>K∩L) hJKe.symm)) j C E hQ (hB'c _).isPreconnected (hB'f _) (hB'n _)
    (iterate_holo d c t) hFn M₀ hCov hFcap hCVold hCVnew hM

end GeneralMultibrot.ActualDLPeriodicTrueStepThree
