/- Assemble the thick connected physical core with an actual omitted
preimage of a true child. This gives a uniform strict inverse factor
on the full core, independent of period, with the real iterate and
ordinary annular collars. -/
module
public import GeneralMultibrot.ActualThickPhysicalCore
public import GeneralMultibrot.ActualThickCoreIterateContraction
public import GeneralMultibrot.ActualPhysicalChildDiskMap
public import GeneralMultibrot.ActualPhaseAChildReservoir
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.CanonicalHyperbolic
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_round_core_contraction {q:ℕ}(hq:2≤q)
    {t T ρ α β δ L:ℝ}(ht:0<t)(htT:t<T)(hT:T<1)(hρ:1<ρ)
    (hα:0<α)(hβ:0<β)(hδ:0<δ)(hL0:0≤L)
    (hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    ∃k:ℝ,0<k∧k<1∧∀{d n:ℕ}(hd:2≤d)(c:ℂ)
      {U V S:Set ℂ}{Y D:Fin q→ Set ℂ}
      (hY:∀i,IsCompact (Y i))(hYc:∀i,IsPreconnected (Y i))
      (hYn:∀i,(Y i).Nontrivial)
      {φ θ:Fin q→ ℂ→ ℂ}(E:∀i,ExteriorPair (Y i) (φ i) (θ i))
      {b:ℂ}(C₁:DiskCoordinates U b),
      let F:=((criticalIter d c)^[n])
      let Core:= (C₁.φ '' ball (0:ℂ) t)\⋃i,closedOrdinaryDisk (Y i) (θ i) ρ
      ∀(C₂:DiskCoordinates V (F b)){ω:ℂ},‖ω‖=1 →
      (∀z∈ball (0:ℂ) 1,C₂.ψ (F (C₁.φ z))=ω*z^d) →
      MapsTo F U V →
      (∀i,closedOrdinaryDisk (Y i) (θ i) ρ⊆C₁.φ '' ball (0:ℂ) t) →
      (∀i,closedOrdinaryDisk (Y i) (θ i) ρ⊆D i) →
      Pairwise (Disjoint on D) →
      U\⋃i,Y i⊆S → IsOpen S → F⁻¹'S⊆S →
      (∀z∈S,deriv F z=0→ F z∉S) →
      (∀y∈V, (∃i,y∈Y i)→ ∀z∈U,F z=y→ z∈C₁.φ '' ball (0:ℂ) t) →
      (∀i,Y i⊆D i) → (∀i,Y i⊆Sᶜ) →
      ∀{next:Fin q→ Fin q},Injective next →
      (∀i,MapsTo F (closedOrdinaryDisk (Y i) (θ i) ρ) (D (next i))) →
      ∀(j:Fin q){W:Set ℂ},closedOrdinaryDisk (Y j) (θ j) ρ⊆W→ InjOn F W →
      ∀{y:ℂ},y∈V→ y≠F b→ y∈Y (next j) →
      ∀{s:ℝ},0<s→ α*s≤‖deriv C₁.φ 0‖→ ‖deriv C₁.φ 0‖≤β*s →
      (∀i,δ*s≤Metric.diam (Y i)) →
      ∀{w:ℂ},w∈Core→ F w∈S→ ∀{P:ℂ→ ℂ}(hP:Univ S P),P 0=w→
      lam S w≤k*‖deriv F w‖*lam S (F w):=by
  let gap:=((T-t)/2)*((1-t)/(1+t)^3)/4
  let ε:=Real.exp (-(2*π*roundEnergyBound ρ L+1))
  let μ:=min (gap*α) (δ*ε/2)
  have hg:0<gap:=by dsimp[gap];have h1:0<T-t:=sub_pos.2 htT;have h2:0<1-t:=sub_pos.2 (htT.trans hT);positivity
  have hμ:0<μ:=lt_min (mul_pos hg hα) (by dsimp[ε];positivity)
  let R:=2*(β/(1-T)^2)
  obtain ⟨k,hk0,hk1,hk⟩:=actual_thick_core_iterate_contraction (show 0≤R by dsimp[R];positivity) hμ
  refine ⟨k,hk0,hk1,?_⟩
  intro d n hd c U V S Y D hY hYc hYn φ θ E b C₁ F Core C₂ ω hω hPow hF hInner hD hDis hSafe hS hInv hCrit hPull hYD hYS next hNext hMap j W hW hInj y hy hyb hyY s hs hαs hβs hDiam w hw hwF P hP hP0
  have hDis':∀i j,i≠j→ Disjoint (closedOrdinaryDisk (Y i) (θ i) ρ) (closedOrdinaryDisk (Y j) (θ j) ρ):=
    fun i j hij=>(hDis hij).mono (hD i) (hD j)
  have hCore:=actual_thick_physical_core hq hY hYc hYn E C₁ ht htT hT hρ hInner hDis'
    hSafe hs hα hβ hδ hL0 hL hαs hβs hDiam
  obtain ⟨z,hz,hFz,hOff⟩:=actual_extra_preimage_outside_children hd hF C₁ C₂ hω hPow
    hNext hYD hDis hMap j hW hInj hy hyb hyY
  have hzC:z∈Core:=⟨hPull y hy ⟨next j,hyY⟩ z hz hFz,fun H=>by
    obtain ⟨i,hi⟩:=mem_iUnion.1 H
    exact hOff i hi⟩
  have hFzOff:F z∉S:=hFz.symm ▸ hYS (next j) hyY
  have hBall:Core⊆closedBall w (R*s):=by
    intro x hx
    rw [mem_closedBall]
    have hT:=dist_triangle x b w
    rw [dist_comm b w] at hT
    exact hT.trans (by dsimp[R];nlinarith [hCore.2.2.2 x hx,hCore.2.2.2 w hw])
  exact hk hd c hS hCore.1 hInv hCrit hP hw hzC hP0 hwF hFzOff s hs hBall hCore.2.2.1

end GeneralMultibrot.ActualCircleEnergySeparation
