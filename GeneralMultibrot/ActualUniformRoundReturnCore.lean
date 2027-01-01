/- The common strict hyperbolic factor for genuine degree-d return
collars with uniformly bounded child periods and diameter ratios.
The constants are chosen before the parameter, period and charts. -/
module
public import GeneralMultibrot.ActualUniformCoreRadiusChoice
public import GeneralMultibrot.ActualDiskCutRadius
public import GeneralMultibrot.ActualFixedAllChildrenExteriorGap
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.CanonicalHyperbolic
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_uniform_round_return_core {d q:ℕ}(hd:2≤d)(hq:2≤q)
    {Rparent Rchild Rtarget δ L:ℝ}(hRp:1<Rparent)(hRc:1<Rchild)(hRt:1<Rtarget)
    (hδ:0<δ)(hL0:0≤L)(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    ∃k t ρ':ℝ,0<k∧k<1∧0<t∧t<1∧1<ρ'∧∀{n:ℕ}{c:ℂ}
      {K U S:Set ℂ}{Y D:Fin q→ Set ℂ}
      (hK:IsCompact K)(hKc:IsPreconnected K)(hKn:K.Nontrivial)
      (hY:∀i,IsCompact (Y i))(hYc:∀i,IsPreconnected (Y i))(hYn:∀i,(Y i).Nontrivial)
      (hYK:∀i,Y i⊆K)
      {φK θK:ℂ→ ℂ}(EK:ExteriorPair K φK θK)
      {φ θ:Fin q→ ℂ→ ℂ}(E:∀i,ExteriorPair (Y i) (φ i) (θ i))
      {b:ℂ}(hb:b∈K)(C₁:DiskCoordinates U b),
      let F:=((criticalIter d c)^[n])
      let V:=roundInside K θK Rtarget
      let Core:=C₁.φ '' ball (0:ℂ) t\⋃i,closedOrdinaryDisk (Y i) (θ i) ρ'
      ∀(C₂:DiskCoordinates V (F b)){ω:ℂ},‖ω‖=1→
      (∀z∈ball (0:ℂ) 1,C₂.ψ (F (C₁.φ z))=ω*z^d)→
      F '' K=K→ K⊆U→ MapsTo F U V→
      roundInside K θK Rparent⊆U→
      (∀i,roundInside (Y i) (θ i) Rchild⊆D i)→ Pairwise (Disjoint on D)→
      (∀i,δ*Metric.diam K≤Metric.diam (Y i))→
      (∀z:ℂ,∀s:ℝ,0<s→ K⊆closedBall z s→ ∀w∈U,dist (F w) z≤s*Rtarget)→
      U\⋃i,Y i⊆S→ IsOpen S→ F⁻¹'S⊆S→
      (∀z∈S,deriv F z=0→ F z∉S)→ (∀i,Y i⊆Sᶜ)→
      ∀{next:Fin q→ Fin q},Injective next→ (∀i,next i≠i)→ (∀i,MapsTo F (Y i) (Y (next i)))→
      ∀(j:Fin q),(∀l:ℕ,0<l→ l≤n→ (criticalIter d c)^[l] 0∉D (next j))→
      (∀a∈K,F a=a→ a∈Core)∧
      (∀{w:ℂ},w∈Core→ F w∈S→ ∀{P:ℂ→ ℂ}(hP:Univ S P),P 0=w→
      lam S w≤k*‖deriv F w‖*lam S (F w)):=by
  let rcut:ℝ:=1+(Rtarget-1)/2
  let r₀:ℝ:=1+(rcut-1)/4
  have hcut:1<rcut:=by dsimp[rcut];linarith
  have hcutT:rcut<Rtarget:=by dsimp[rcut];linarith
  have hr₀:1<r₀:=by dsimp[r₀];linarith
  have hr₀cut:r₀<rcut:=by dsimp[r₀];linarith
  have hSq:r₀^2≤(rcut^2+1)/2:=by dsimp[r₀];nlinarith [sq_nonneg (rcut-1)]
  let σ:ℝ:=1/(1+Real.exp (-(2*π*roundEnergyBound rcut L+1)))
  have hσ:σ<1:=by dsimp[σ];apply (div_lt_iff₀ (by positivity)).2;linarith [Real.exp_pos (-(2*π*roundEnergyBound rcut L+1))]
  obtain ⟨t₀,t,T,ht₀,ht₀t,htT,hT,hσt⟩:=actual_uniform_chart_radii (d:=d) hσ
  let α:ℝ:=(1-t₀)^2/2
  let β:ℝ:=256*Rtarget
  have hα:0<α:=by dsimp[α];have H:0<1-t₀:=sub_pos.2 (ht₀t.trans (htT.trans hT));positivity
  have hβ:0<β:=by dsimp[β];positivity
  let rchild:ℝ:=1+(Rchild-1)/2
  have hrc:1<rchild:=by dsimp[rchild];linarith
  have hrcR:rchild<Rchild:=by dsimp[rchild];linarith
  let ε:ℝ:=Real.exp (-(2*π*roundEnergyBound rchild L+1))
  have hε:0<ε:=Real.exp_pos _
  obtain ⟨R₀,ρ,ρ',m,hm,hR₀,hR₀p,hρ',hρ'ρ,hρ₀,hρC,hρε,hM₀,hM,hρm,hρr⟩:=
    actual_uniform_core_radius_choice (Rtarget:=Rtarget) (M:=max 2 (32*Rtarget/δ))
      hRp hRc hr₀ hε
  have hρ:1<ρ:=hρ'.trans hρ'ρ
  have hρ'₀:ρ'<R₀:=hρ'ρ.trans hρ₀
  have hρ'm:ρ'^m<Rchild:=(pow_le_pow_left₀ (by linarith) hρ'ρ.le m).trans_lt hρm
  have hρ'r:ρ'^m≤r₀:=(pow_le_pow_left₀ (by linarith) hρ'ρ.le m).trans hρr.le
  obtain ⟨k,hk,hk1,hCore⟩:=actual_round_core_contraction hq (ht₀.trans ht₀t) htT hT hρ'
      hα hβ hδ hL0 hL
  refine ⟨k,t,ρ',hk,hk1,ht₀.trans ht₀t,htT.trans hT,hρ',?_⟩
  intro n c K U S Y D hK hKc hKn hY hYc hYn hYK φK θK EK φ θ E b hb C₁ F V Core C₂ ω hω hPow hFK hKU hF hU hD hDis hDiam hBound hSafe hS hInv hCrit hYS next hNext hNextne hMap j hAvoid
  have hFh:Differentiable ℂ F:=LittleCycleDynamics.iterate_holo d c n
  have hFKm:MapsTo F K K:=fun z hz=>hFK ▸ mem_image_of_mem F hz
  have hFb:F b∈K:=hFKm hb
  have hV:K⊆V:=subset_union_left
  have hs:0<Metric.diam K:=Metric.diam_pos hKn hK.isBounded
  have hInner:=actual_ordinary_inner_disk_coordinate_radius hK hKc hKn.nonempty EK hFb
    hr₀ hr₀cut hcutT hSq hL0 hL C₂
  have hKin:∀z∈K,‖C₂.ψ z‖≤σ:=fun z hz=>hInner z ((actual_closed_ordinary_disk hK hKc hKn.nonempty EK hr₀).2.2 hz)
  have hVbound:∀z∈V,dist z (F b)≤Rtarget*Metric.diam K:=by
    intro z hz
    have hB:K⊆closedBall (F b) (Metric.diam K):=fun u hu=>mem_closedBall.2 (Metric.dist_le_diam_of_mem hK.isBounded hu hFb)
    rcases hz with hz|⟨hz,hzr⟩
    · exact (mem_closedBall.1 (hB hz)).trans (by nlinarith)
    · have H:=actual_exterior_radius_upper hK EK hs hB (EK.theta_maps hz)
      rw [EK.right z hz] at H
      exact H.trans (by nlinarith [hzr.le])
  have hScale:=actual_return_disk_scale_control (show 0<d by omega) hK.isBounded hKn hKU hV
    hF hFK hb C₁ C₂ hω hPow hRt.le ht₀ (ht₀t.trans (htT.trans hT)) hσt.le hVbound hKin
  have hInnerAll:∀i,closedOrdinaryDisk (Y i) (θ i) ρ'⊆C₁.φ '' ball (0:ℂ) t:=fun i=>
    actual_power_disk_child_containment (show 0<d by omega) hK hKn.nonempty EK hFh hFKm hF
      C₁ C₂ hω hPow hR₀ hR₀p hρ' hρ'₀ hr₀ (ht₀.trans ht₀t) (htT.trans hT)
      (hσt.trans_le (pow_le_pow_left₀ ht₀.le ht₀t.le d)) hU rfl hRt hInner hM₀ hρ'r (hY i) (hYK i) (E i)
  have hYD:∀i,Y i⊆D i:=fun i=>subset_union_left.trans (hD i)
  have hChildD:∀i,closedOrdinaryDisk (Y i) (θ i) ρ'⊆D i:=by
    intro i z hz
    apply hD
    rw [ordinaryNorm_roundInside_eq hRc]
    exact (show ordinaryNorm (Y i) (θ i) z≤ρ' from hz).trans_lt (hρ'ρ.trans hρC)
  have hPull:∀y∈V,(∃i,y∈Y i)→ ∀z∈U,F z=y→ z∈C₁.φ '' ball (0:ℂ) t:=by
    intro y hy ⟨i,hi⟩ z hz hzF
    have hN:=hScale.2.2 z hz (hzF.symm ▸ hYK i hi)
    exact ⟨C₁.ψ z,mem_ball_zero_iff.2 (hN.trans_lt ht₀t),C₁.left z hz⟩
  have hMapDisk:=actual_physical_child_disk_map hK hKn hY (fun i=>(hYn i).nonempty) hYK
    EK E hFh hMap hRp hRc (zero_lt_one.trans hRt) hδ hDiam hU hD hBound hR₀ hR₀p hρ' hρ'₀ hM hρ'm
  have hAnchor:=actual_uniform_fixed_all_children_exterior_gap hK hKn hY (fun i=>(hYn i).nonempty)
    hYK EK E hFh (fun i=>⟨next i,hNextne i,hMap i⟩) hRp hRc
    (zero_lt_one.trans hRt) hδ hDiam hU hD hDis hBound hR₀ hR₀p hρ hρ₀ hρC hm hM hρm
  obtain ⟨a,ha⟩:=(hYn j).nonempty
  have hAvoid':∀l:ℕ,0<l→ l≤n→ (criticalIter d c)^[l] 0∉roundInside (Y (next j)) (θ (next j)) Rchild:=
    fun l hl hln H=>hAvoid l hl hln (hD _ H)
  have hUnram:=actual_unramified_child_collar hd c (hYc j) (hY (next j)) (hYn (next j)).nonempty
    (E j) (E (next j)) (hMap j) ha hrc hrcR hAvoid' hL0 hL
  let W:=connectedComponentIn (F⁻¹'roundInside (Y (next j)) (θ (next j)) Rchild) a
  have hW:closedOrdinaryDisk (Y j) (θ j) ρ'⊆W:=by
    intro z hz
    apply hUnram.2
    rw [ordinaryNorm_roundInside_eq (show 1<1+ε by linarith)]
    exact (show ordinaryNorm (Y j) (θ j) z≤ρ' from hz).trans_lt (hρ'ρ.trans hρε)
  obtain ⟨y,hy,hyb⟩:∃y∈Y (next j),y≠F b:=by
    obtain ⟨u,hu,v,hv,huv⟩:=hYn (next j)
    by_cases h:u=F b
    · exact ⟨v,hv,by intro e;exact huv (h.trans e.symm)⟩
    · exact ⟨u,hu,h⟩
  have hyV:=hV (hYK (next j) hy)
  refine ⟨?_,?_⟩
  · intro a ha hFa
    have haU:=hKU ha
    have haInner:‖C₁.ψ a‖<t:=(hScale.2.2 a haU (hFa.symm ▸ ha)).trans_lt ht₀t
    refine ⟨⟨C₁.ψ a,mem_ball_zero_iff.2 haInner,C₁.left a haU⟩,?_⟩
    intro H
    obtain ⟨i,hi⟩:=mem_iUnion.1 H
    have A:=hAnchor i a hFa
    have hn:‖θ i a‖≤ρ':=by simpa [closedOrdinaryDisk,ordinaryNorm,A.1] using hi
    exact (not_le.2 hρ'ρ) (A.2.trans hn)
  · exact hCore hd c hY hYc hYn E C₁ C₂ hω hPow hF hInnerAll hChildD hDis hSafe hS hInv hCrit
      hPull hYD hYS hNext hMapDisk j hW hUnram.1 hyV hyb hy hs
      (by convert hScale.1 using 1 <;> dsimp[α] <;> ring)
      (by convert hScale.2.1 using 1 <;> dsimp[β] <;> ring)
      hDiam

end GeneralMultibrot.ActualCircleEnergySeparation
