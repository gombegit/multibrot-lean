/- Actual all-phase host chart and literal young compact petal
family, on the SAME retained full axes. All different child
holes are excluded from the prescribed safe neighborhood.
Reconstructed unverified. -/
module
public import GeneralMultibrot.ActualB13B8RetainedPhaseProvider
public import GeneralMultibrot.ActualB13PhysicalPetalAllPhases
public import GeneralMultibrot.ActualPhaseAHostSection
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3000000
local notation "𝔻" => ball (0:ℂ) 1

abbrev phasePetal {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}(T:Tower hd c b B)
    (n:ℕ)(i:Fin (T.p n))(j:Fin (T.q n)):Set ℂ:=
  (criticalIter d c)^[j.val*T.p n+i.val+1] ''littleFill (T.L (n+1))

abbrev phaseChild {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}(T:Tower hd c b B)
    (n:ℕ)(i:Fin (T.p n))(j:Fin (T.q n)):Set ℂ:=
  T.K (n+1) (T.child n i j)

abbrev phaseHost {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}(T:Tower hd c b B)
    (n:ℕ)(i:Fin (T.p n)):Set ℂ:=
  cell d hd c (marks d c T.p₀ T.q T.y T.X₀ n) 1 ((T.cell n).sample i)

abbrev phaseDivider {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}(T:Tower hd c b B)
    (n:ℕ)(i:Fin (T.p n)):ℂ:=(criticalIter d c)^[i.val] (T.cell (n+1)).y

abbrev phaseSafeHost {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}(T:Tower hd c b B)
    (n:ℕ)(i:Fin (T.p n))(j:Fin (T.q n)):Set ℂ:=
  phaseHost T n i \ ⋃k:{k:Fin (T.q n)//k≠j},phaseChild T n i k.val

structure PhasePetalHostData {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C:ℝ}
    (V:RetainedB8Tower T hc Hphys m H C)(n:ℕ)(i:Fin (T.p n)) where
  g:ℂ→ℂ
  hostOpen:IsOpen (phaseHost T n i)
  hostPetals:T.K n i⊆phaseHost T n i
  gd:DifferentiableOn ℂ g (phaseHost T n i)
  gi:InjOn g (phaseHost T n i)
  gm:MapsTo g (phaseHost T n i) 𝔻
  physical:∀z∈phaseHost T n i,(V.W n i).σ (g z)=z
  cap:∀z∈T.K n i,g z=(V.W n i).D.ψ ((V.W n i).A.H z)
  divider:g (phaseDivider T n i)=(V.W n i).p 0
  petals:∀j,phasePetal T n i j⊆T.K n i∧
    IsCompact (phasePetal T n i j)∧IsPreconnected (phasePetal T n i j)∧
    IsPreconnected (phasePetal T n i j)ᶜ∧(phasePetal T n i j).Nontrivial∧
    phaseDivider T n i∈phasePetal T n i j\phaseChild T n i j
  children:∀j,phaseChild T n i j⊆phasePetal T n i j∧
    IsCompact (phaseChild T n i j)∧IsPreconnected (phaseChild T n i j)∧
    IsPreconnected (phaseChild T n i j)ᶜ∧(phaseChild T n i j).Nontrivial
  cross:∀j k,j≠k→Disjoint (phasePetal T n i j) (phaseChild T n i k)
  childImage:∀j,g ''phaseChild T n i j=(V.W n i).Z j
  petalImage:∀j,g ''phasePetal T n i j=(V.W n i).D.ψ '' ((V.W n i).A.H ''phasePetal T n i j)

theorem actual_phase_petal_host_data {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C:ℝ}
    (V:RetainedB8Tower T hc Hphys m H C)(n:ℕ)(i:Fin (T.p n)):
    Nonempty (PhasePetalHostData V n i):=by
  let A:=(V.full n i).data
  let W:=V.W n i
  obtain ⟨g,hgd,hgi,hgm,hge,hOut,O,hOo,hKO,hOΩ,hOV,hO⟩:=
    actual_phase_A_host_section hd (T.qBound n).1 hc (T.yPeriod n)
      (T.L n) (T.L (n+1)) (T.G n) (T.G (n+1)) (T.cell n) (T.cell (n+1)) (T.nest n)
      i A.B A.D₂
  obtain ⟨hKΩ,hQ,hT,hDis,hCross⟩:=actual_PhaseA_all_phase_physical_petals hd (T.qBound n).1 (T.qBound (n+1)).1 hc (T.yPeriod n)
    (T.L n) (T.L (n+1)) (T.L (n+2)) (T.G n) (T.G (n+1)) (T.G (n+2))
    (T.cell n) (T.cell (n+1)) (T.nest n) (T.yPeriod (n+1)) (T.cell (n+2)) (T.nest (n+1)) i
  have hGK:∀z∈T.K n i,g z=W.D.ψ (W.A.H z):=fun z hz=>hO z (hKO hz)
  let j₀:Fin (T.q n):=⟨0,by have:2≤T.q n:=(T.qBound n).1;omega⟩
  have ha:phaseDivider T n i∈T.K n i:=(hQ j₀).1 ((hQ j₀).2.2.2.2.2.1)
  have hPin:g (phaseDivider T n i)=W.p 0:=(hGK _ ha).trans A.hp0.symm
  have hP(j:Fin (T.q n)):g ''phasePetal T n i j=W.D.ψ '' (W.A.H ''phasePetal T n i j):=by
    conv_rhs => rw [← image_comp]
    exact image_congr (fun z hz=>hGK _ ((hQ j).1 hz))
  have hT'(j:Fin (T.q n)):g ''phaseChild T n i j=W.Z j:=by
    change g ''phaseChild T n i j=W.D.ψ '' (W.A.H ''phaseChild T n i j)
    conv_rhs => rw [← image_comp]
    exact image_congr (fun z hz=>hGK _ ((hQ j).1 ((hT j).1 hz)))
  exact ⟨⟨g, (T.cell n).jordan i |>.isOpen,hKΩ,hgd,hgi,hgm,hge,hGK,hPin,hQ,hT,hCross,hT',hP⟩⟩

theorem PhasePetalHostData.safe_open {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C:ℝ}
    {V:RetainedB8Tower T hc Hphys m H C}{n:ℕ}{i:Fin (T.p n)}(A:PhasePetalHostData V n i)
    (j:Fin (T.q n)):
    IsOpen (phaseSafeHost T n i j)∧phasePetal T n i j⊆phaseSafeHost T n i j:=by
  classical
  refine ⟨A.hostOpen.sdiff (isClosed_iUnion_of_finite fun k=>((A.children k.val).2.1).isClosed),?_⟩
  intro z hz
  refine ⟨A.hostPetals ((A.petals j).1 hz),?_⟩
  intro h
  obtain ⟨k,hk⟩:=mem_iUnion.1 h
  exact disjoint_left.1 (A.cross j k.val (Ne.symm k.property)) hz hk

theorem PhasePetalHostData.free_image {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C:ℝ}
    {V:RetainedB8Tower T hc Hphys m H C}{n:ℕ}{i:Fin (T.p n)}(A:PhasePetalHostData V n i)
    (j:Fin (T.q n)){W:Set ℂ}(hW:W⊆phaseSafeHost T n i j):
    A.g ''W\A.g ''phaseChild T n i j⊆(V.W n i).Ω:=by
  rintro z ⟨⟨x,hx,rfl⟩,hn⟩
  have hxΩ:x∈phaseHost T n i:=(hW hx).1
  refine ⟨A.gm hxΩ,?_⟩
  intro h
  obtain ⟨k,hk⟩:=mem_iUnion.1 h
  by_cases he:k=j
  · subst k;exact hn (A.childImage j |>.symm ▸ hk)
  rw[←A.childImage] at hk
  obtain ⟨y,hy,hyy⟩:=hk
  have hyΩ:y∈phaseHost T n i:=A.hostPetals ((A.petals k).1 ((A.children k).1 hy))
  have heq:y=x:=A.gi hyΩ hxΩ hyy
  exact (hW hx).2 (mem_iUnion.2 ⟨⟨k,he⟩,heq ▸ hy⟩)

end GeneralMultibrot.ActualNormalizedFilledEnd
