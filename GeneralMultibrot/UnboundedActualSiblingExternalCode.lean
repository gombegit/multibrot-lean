/- External angles of the actual, directed center inverse branches. The
physical branch code is not identified with an opposite endpoint. -/
module
public import GeneralMultibrot.UnboundedActualSiblingSlitBranches
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedActualSiblingExternalCode
open UnboundedActualSiblingSlitBranches UnboundedActualSiblingSlit UnboundedActualSiblingBranchResidue
open CenterPhaseDynamics CenterPhaseJordan CenterContactDynamics CenterInternalFixedMarks
open ActualDynamicalRayOrder ActualDynamicalRaySectors ActualDynamicalSectorSeparation
open ActualRayStripPullback ActualTubeSheetSelection ActualBasedRayTransfer
open UnboundedPunctureCharts
open UnboundedActualCenterWind (centerMarks)
set_option maxHeartbeats 2500000

/-- Every actual inverse on the slit which maps it into itself has one
actual integer block throughout the entire, literal exterior strip. -/
theorem actual_slit_branch_external {d n:ℕ} {c:ℂ} (hd:2≤d)
    (hc:c∈multibrotSet d) {A B:ℝ} {q:ℂ}
    (hAB:A<B) (hB1:B<A+1)
    (hA:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>]0) (𝓝 q))
    (hB:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>]0) (𝓝 q))
    {Ω:Set ℂ} (hNo:Disjoint Ω (centerMarks d c))
    (hExt:exteriorSector hd c A B⊆Ω)
    (hSector:Ω⊆connectedComponentIn (actualClosedRay hd c A q∪actualClosedRay hd c B q)ᶜ
        (physicalStrip hd c (1,(A+B)/2)))
    {g:ℂ→ℂ} (hGc:ContinuousOn g Ω) (hGm:MapsTo g Ω Ω)
    (hEq:∀ w∈Ω,(criticalIter d c)^[n] (g w)=w) :
    ∃ a:ℤ, (∀ s>0,∀ θ∈Ioo A B,
      g (physicalStrip hd c (s,θ))=
        physicalStrip hd c (s/(d:ℝ)^n,(a+θ)/(d:ℝ)^n)) ∧
      ∀ θ∈Ioo A B,(a+θ)/(d:ℝ)^n∈Ioo A B := by
  let E:=Ioi (0:ℝ) ×ˢ Ioo A B
  let p₀:ℝ×ℝ:=(1,(A+B)/2)
  have hp₀:p₀∈E := ⟨one_pos,by constructor <;> dsimp [p₀] <;> linarith⟩
  have hP : MapsTo (physicalStrip hd c) E Ω := fun p hp=>hExt ⟨p,hp,rfl⟩
  have hPc : ContinuousOn (physicalStrip hd c) E :=
    (continuousOn_physicalStrip hd hc).mono fun _ hp=>hp.1
  have hdR : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have hD : 0<(d:ℝ)^n := pow_pos hdR _
  let x:=g (physicalStrip hd c p₀)
  have hxΩ:x∈Ω:=hGm (hP hp₀)
  have hReturn:=hEq _ (hP hp₀)
  have hxG : 0<greenPotential d c x := by
    have hh := congrArg (greenPotential d c) hReturn
    rw [greenPotential_iterate d hd,physicalStrip_green hd hc hp₀.1] at hh
    by_contra h
    have he : greenPotential d c x=0 := le_antisymm (not_lt.1 h) (greenPotential_nonneg d hd c x)
    change (d:ℝ)^n*greenPotential d c x=p₀.1 at hh
    rw [he,mul_zero] at hh
    exact hp₀.1.ne' hh.symm
  obtain ⟨_,_,hSides,_,_,hOp⟩:=dynamical_ray_pair_two_components hd hc hAB hB1 hA hB
  have hxL:x∉actualClosedRay hd c A q∪actualClosedRay hd c B q:=fun h=>connectedComponentIn_subset _ _ (hSector hxΩ) h
  have hxExt:x∈exteriorSector hd c A B :=
    (exterior_point_on_one_side hd hc hAB hB1 hA hB hxG hxL).resolve_right
      (fun h=>Set.disjoint_left.1 hSides (hSector hxΩ) (hOp h))
  obtain ⟨u,hu,he⟩:=hxExt
  have hU := physicalStrip_iterate hd hc hu.1 n
  rw [he,hReturn] at hU
  obtain ⟨he1,a,he2⟩:=(physicalStrip_fibers hd hc hp₀.1 (show 0<(d:ℝ)^n*u.1 from mul_pos hD hu.1)).1 hU
  let B1:=fun p:ℝ×ℝ=>physicalStrip hd c (p.1/(d:ℝ)^n,(a+p.2)/(d:ℝ)^n)
  have hAt0 : B1 p₀=x := by
    have h1:u.1=p₀.1/(d:ℝ)^n:=(eq_div_iff hD.ne').2 (by linarith)
    have h2:u.2=(a+p₀.2)/(d:ℝ)^n:=(eq_div_iff hD.ne').2 (by linarith)
    have hUeq:u=(p₀.1/(d:ℝ)^n,(a+p₀.2)/(d:ℝ)^n):=Prod.ext h1 h2
    rw [hUeq] at he
    exact he
  have hBc:ContinuousOn B1 E := (continuousOn_physicalStrip hd hc).comp (by fun_prop) (fun p hp=>div_pos hp.1 hD)
  have hBack : ∀ p∈E,(criticalIter d c)^[n] (B1 p)=physicalStrip hd c p := by
    intro p hp
    dsimp [B1]
    rw [physicalStrip_iterate hd hc (div_pos hp.1 hD) n,mul_div_cancel₀ _ hD.ne',mul_div_cancel₀ _ hD.ne',add_comm]
    exact physical_turn hd c p.1 p.2 a
  have hId : ∀ p∈E,g (physicalStrip hd c p)=B1 p :=
    lift_eq (isPreconnected_Ioi.prod isPreconnected_Ioo) (hGc.comp hPc hP) hBc
      (fun p hp=>local_iterate_inj_of_avoids_marks hd c n (by
        change (criticalIter d c)^[n] (g (physicalStrip hd c p))∉centerMarks d c
        rw [hEq _ (hP hp)];exact fun h=>Set.disjoint_left.1 hNo (hP hp) h))
      (fun p hp=>(hEq _ (hP hp)).trans (hBack p hp).symm) hp₀ hAt0.symm
  refine ⟨a,fun s hs θ ht=>hId (s,θ) ⟨hs,ht⟩,?_⟩
  -- The same branch cannot cross either actual marked boundary ray.
  let v:=fun θ:ℝ=>(a+θ)/(d:ℝ)^n
  have hv:Continuous v := by fun_prop
  have hv₀:v p₀.2∈Ioo A B := by dsimp [v];rw [←show u.2=(a+p₀.2)/(d:ℝ)^n from (eq_div_iff hD.ne').2 (by linarith)];exact hu.2
  have hvAvoid:∀ θ∈Ioo A B,v θ∉({A,B}:Set ℝ) := by
    intro θ hθ hvBad
    have hInside : B1 (1,θ)∈Ω := (hId (1,θ) ⟨one_pos,hθ⟩) ▸ hGm (hP (show (1,θ)∈E from ⟨one_pos,hθ⟩))
    have hNoL := fun h=>connectedComponentIn_subset _ _ (hSector hInside) h
    have hs : 0<(1:ℝ)/(d:ℝ)^n := div_pos one_pos hD
    rcases (show v θ=A∨v θ=B by simpa using hvBad) with h|h
    · exact hNoL (Or.inl ⟨_,hs.le,by simp [completedRay,extendLanding,hD,B1,v,h]⟩)
    · exact hNoL (Or.inr ⟨_,hs.le,by simp [completedRay,extendLanding,hD,B1,v,h]⟩)
  intro θ hθ
  constructor
  · by_contra! h
    have hpre : IsPreconnected (v '' Ioo A B) := isPreconnected_Ioo.image _ hv.continuousOn
    have he : A∈v '' Ioo A B := hpre.Icc_subset ⟨θ,hθ,rfl⟩ ⟨p₀.2,hp₀.2,rfl⟩ ⟨h,hv₀.1.le⟩
    obtain ⟨u,hu,heu⟩:=he
    exact hvAvoid u hu (by simp [heu])
  · by_contra! h
    have hpre : IsPreconnected (v '' Ioo A B) := isPreconnected_Ioo.image _ hv.continuousOn
    have he : B∈v '' Ioo A B := hpre.Icc_subset ⟨p₀.2,hp₀.2,rfl⟩ ⟨θ,hθ,rfl⟩ ⟨hv₀.2.le,h⟩
    obtain ⟨u,hu,heu⟩:=he
    exact hvAvoid u hu (by simp [heu])

end GeneralMultibrot.UnboundedActualSiblingExternalCode
