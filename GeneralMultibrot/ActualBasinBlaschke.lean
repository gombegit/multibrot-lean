/- Actual normalized Blaschke model of a unicritical immediate-basin return. -/
module
public import GeneralMultibrot.CenterBasinChart
public import GeneralMultibrot.ActualFirstReturnLifting
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Moebius

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.CriticalFatouSheet
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.CenterBasinChart GeneralMultibrot.ActualFirstReturnLifting
namespace GeneralMultibrot.ActualBasinBlaschke
set_option maxHeartbeats 1000000

theorem periodic_basin_proper_radius {d p : ℕ} (hd : 2≤d) {c : ℂ}
    {z₀ a : ℂ} (hz₀ : z₀∈interior (filledJuliaSet d c)) (ha : a∈fatouComponent d c z₀) (hPer : (criticalIter d c)^[p] a=a)
    (G : BasinDisc (fatouComponent d c z₀) a)
    {r : ℝ} (hr : 0<r) (hr' : r<1) :
    ∃ s<1,∀ z∈ball (0:ℂ) 1,
      ‖G.φ ((criticalIter d c)^[p] (G.ψ z))‖≤r→‖z‖≤s := by
  let U := fatouComponent d c z₀
  let F := (criticalIter d c)^[p]
  have hF : MapsTo F U U := by
    intro w hw
    have he := mem_image_of_mem F hw
    have haI : a∈interior (filledJuliaSet d c) := connectedComponentIn_subset _ _ ha
    have hComp : U=fatouComponent d c a := connectedComponentIn_eq ha
    change F w∈F '' U at he
    rw [hComp] at he
    change F w∈(criticalIter d c)^[p] '' fatouComponent d c a at he
    rw [iterate_image_fatouComponent hd haI p,hPer] at he
    exact hComp.symm ▸ he
  have hUc : IsCompact (closure U) := (isCompact_filledJuliaSet hd c).of_isClosed_subset isClosed_closure
    (closure_minimal ((connectedComponentIn_subset _ _).trans interior_subset) (isClosed_filledJuliaSet hd c))
  have hUsub : U⊆interior (filledJuliaSet d c) := connectedComponentIn_subset _ _
  let K := G.ψ '' closedBall (0:ℂ) r
  have hK : IsCompact K := (isCompact_closedBall 0 r).image_of_continuousOn
    (G.ψholo.continuousOn.mono (closedBall_subset_ball hr'))
  have hKU : K⊆U := image_subset_iff.mpr (G.ψbij.mapsTo.mono (closedBall_subset_ball hr') subset_rfl)
  let C := closure U∩F⁻¹' K
  have hCc : IsCompact C := hUc.inter_right (hK.isClosed.preimage (iterate_holo d c p).continuous)
  have hCU : C⊆U := by
    intro z hz
    have hFz : F z∈interior (filledJuliaSet d c) := hUsub (hKU hz.2)
    have hzI : z∈interior (filledJuliaSet d c) := by
      change z∈(criticalIter d c)^[p] ⁻¹' interior (filledJuliaSet d c) at hFz
      rwa [iterate_preimage_interior hd c] at hFz
    have hcl : closure U⊆U∪(interior (filledJuliaSet d c))ᶜ := by
      simpa [U,fatouComponent] using CutTopology.closure_comp (X:=ℂ) isOpen_interior.isClosed_compl z₀
    exact (hcl hz.1).resolve_right (fun h=>h hzI)
  have hCc' : IsCompact ((norm ∘ G.φ) '' C) := hCc.image_of_continuousOn
    ((G.normφ.differentiableOn.continuousOn.mono hCU).norm)
  have hC0 : a∈C := by
    refine ⟨subset_closure G.normφ.base_mem,?_⟩
    change F a∈K
    rw [show F a=a from hPer]
    exact ⟨0,mem_closedBall_self hr.le,G.ψ0⟩
  obtain ⟨s,⟨w,hw,rfl⟩,hs⟩ := hCc'.exists_isGreatest ⟨0,⟨a,hC0,by simp [G.normφ.map_base]⟩⟩
  refine ⟨_,mem_ball_zero_iff.mp (G.normφ.mapsTo (hCU hw)),fun z hz hzr=>?_⟩
  have hψz : G.ψ z∈U := G.ψbij.mapsTo hz
  have hFz : F (G.ψ z)∈U := hF hψz
  have hzC : G.ψ z∈C := by
    refine ⟨subset_closure hψz,?_⟩
    change F (G.ψ z)∈G.ψ '' closedBall 0 r
    exact ⟨G.φ (F (G.ψ z)),mem_closedBall_zero_iff.mpr hzr,G.inv.2 hFz⟩
  have hle := hs (mem_image_of_mem (norm ∘ G.φ) hzC)
  change ‖G.φ (G.ψ z)‖≤_ at hle
  rwa [G.inv.1 hz] at hle

/-- The unbundled disk automorphism with prescribed zero. -/
def m (a z : ℂ) : ℂ := (z-a)/(1-(starRingEnd ℂ) a*z)

lemma m_maps {a:ℂ} (ha:‖a‖<1) : MapsTo (m a) (ball 0 1) (ball 0 1) :=
  TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha

lemma m_holo {a:ℂ} (ha:‖a‖<1) : DifferentiableOn ℂ (m a) (ball 0 1) :=
  TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha

lemma m_inv {a:ℂ} (ha:‖a‖<1) : LeftInvOn (m (-a)) (m a) (ball 0 1) :=
  TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha

lemma m_inj {a:ℂ} (ha:‖a‖<1) : InjOn (m a) (ball 0 1) := (m_inv ha).injOn

@[simp] lemma m_zero (a:ℂ) : m a 0= -a := by simp [m]
@[simp] lemma m_self (a:ℂ) : m a a=0 := by simp [m]

lemma m_small_preimage {a:ℂ} (ha:‖a‖<1) {r:ℝ} (hr:0≤r) (hr':r<1) :
    ∃ s:ℝ, 0≤s ∧ s<1 ∧ ∀ z∈ball (0:ℂ) 1, ‖m a z‖≤r → ‖z‖≤s := by
  have hna : ‖-a‖<1 := by simpa
  let K := m (-a) '' closedBall (0:ℂ) r
  have hK : IsCompact K := (isCompact_closedBall 0 r).image_of_continuousOn
    ((m_holo hna).continuousOn.mono (closedBall_subset_ball hr'))
  have hKsub : K⊆ball (0:ℂ) 1 := image_subset_iff.mpr ((m_maps hna).mono_left (closedBall_subset_ball hr'))
  have hKne : ((norm : ℂ→ℝ) '' K).Nonempty :=
    (Set.Nonempty.image (m (-a)) ⟨0,mem_closedBall_self hr⟩).image norm
  obtain ⟨s,⟨x,hx,rfl⟩,hs⟩ := (hK.image continuous_norm).exists_isGreatest hKne
  refine ⟨_,norm_nonneg _,mem_ball_zero_iff.mp (hKsub hx),?_⟩
  intro z hz hz'
  apply hs
  apply mem_image_of_mem norm
  refine ⟨m a z,mem_closedBall_zero_iff.mpr hz',m_inv ha hz⟩

/-- Actual Blaschke factorization on the true critical-value Fatou
component, centered at a genuine fixed point of its minimal return.
No proper-map classification is assumed. -/
theorem actual_return_blaschke {d p:ℕ} (hd:2≤d) {c a:ℂ}
    (hc:c∈interior (filledJuliaSet d c))
    (hp:0<p)
    (hU:(criticalIter d c)^[p] '' fatouComponent d c c=fatouComponent d c c)
    (hmin:∀ j:ℕ,0<j→j<p→
      (criticalIter d c)^[j] '' fatouComponent d c c≠fatouComponent d c c)
    (ha:a∈fatouComponent d c c)
    (hfix:(criticalIter d c)^[p] a=a)
    (G:BasinDisc (fatouComponent d c c) a) :
    ∃ u v χ:ℂ, ‖u‖<1 ∧ ‖v‖<1 ∧ ‖χ‖=1 ∧
      v=G.φ c ∧ (criticalIter d c)^[p-1] (G.ψ u)=0 ∧
      -v=χ*(-u)^d ∧
      (∀ z∈ball (0:ℂ) 1,
        G.φ ((criticalIter d c)^[p] (G.ψ z))=m (-v) (χ*(m u z)^d)) := by
  let U := fatouComponent d c c
  let C := fatouComponent d c 0
  let F := (criticalIter d c)^[p]
  let A := (criticalIter d c)^[p-1]
  let D := ball (0:ℂ) 1
  obtain ⟨h0,hA,I,hI,hIm,hIL,hIR⟩ := criticalValue_firstReturn_prefix hd hc hp hU hmin
  have hUo : IsOpen U := fatouComponent_isOpen d c c
  have hC0 : (0:ℂ)∈C := mem_connectedComponentIn h0
  have hcU : c∈U := mem_connectedComponentIn hc
  let b := I 0
  have hbU : b∈U := hIm hC0
  have hb : A b=0 := hIR hC0
  let u := G.φ b
  let v := G.φ c
  have huD : u∈D := G.normφ.mapsTo hbU
  have hvD : v∈D := G.normφ.mapsTo hcU
  have hu : ‖u‖<1 := mem_ball_zero_iff.mp huD
  have hv : ‖v‖<1 := mem_ball_zero_iff.mp hvD
  have hnu : ‖-u‖<1 := by simpa
  have hnv : ‖-v‖<1 := by simpa
  have hF : MapsTo F U U := by
    intro z hz
    have hz' := mem_image_of_mem F hz
    rwa [show F '' U=U from hU] at hz'
  have hF_eq (z:ℂ) : F z=(A z)^d+c := by
    change (criticalIter d c)^[p] z=((criticalIter d c)^[p-1] z)^d+c
    rw [show p=(p-1).succ by omega,iterate_succ_apply']
    rfl
  let B := G.φ ∘ F ∘ G.ψ
  have hBh : DifferentiableOn ℂ B D := G.normφ.differentiableOn.comp
    ((iterate_holo d c p).differentiableOn.comp G.ψholo (mapsTo_univ _ _))
    (hF.comp G.ψbij.mapsTo)
  have hBm : MapsTo B D D := G.normφ.mapsTo.comp (hF.comp G.ψbij.mapsTo)
  let H := m v ∘ B ∘ m (-u)
  have hHm : MapsTo H D D := (m_maps hv).comp (hBm.comp (m_maps hnu))
  have hHh : DifferentiableOn ℂ H D := (m_holo hv).comp
    (hBh.comp (m_holo hnu) (m_maps hnu)) (hBm.comp (m_maps hnu))
  have hψu : G.ψ u=b := G.inv.2 hbU
  have hH0 : H 0=0 := by
    change m v (G.φ (F (G.ψ (m (-u) 0))))=0
    rw [m_zero,neg_neg,hψu,hF_eq,hb,zero_pow (by omega : d≠0),zero_add,m_self]
  have hHzero (z:ℂ) (hz:z∈D) (hz0:H z=0) : z=0 := by
    have h1 : B (m (-u) z)=v := m_inj hv
      (hBm (m_maps hnu hz)) hvD (hz0.trans (m_self v).symm)
    have h2 : F (G.ψ (m (-u) z))=c := G.normφ.injOn
      (hF (G.ψbij.mapsTo (m_maps hnu hz))) hcU h1
    rw [hF_eq] at h2
    have h2' : (A (G.ψ (m (-u) z)))^d=0 := add_right_cancel (h2.trans (zero_add c).symm)
    have h3 : G.ψ (m (-u) z)=b := hA.injOn
      (G.ψbij.mapsTo (m_maps hnu hz)) hbU ((eq_zero_of_pow_eq_zero h2').trans hb.symm)
    have h4 : m (-u) z=u := G.ψbij.injOn (m_maps hnu hz) huD (h3.trans hψu.symm)
    exact m_inj hnu hz (mem_ball_self one_pos) (h4.trans (by simp))
  have hHord : analyticOrderAt H 0=(d:ℕ∞) := by
    let L := A ∘ G.ψ ∘ m (-u)
    have hLh : DifferentiableOn ℂ L D := (iterate_holo d c (p-1)).differentiableOn.comp
      (G.ψholo.comp (m_holo hnu) (m_maps hnu)) (mapsTo_univ _ _)
    have hLinj : InjOn L D := hA.injOn.comp
      (G.ψbij.injOn.comp (m_inj hnu) (m_maps hnu)) (G.ψbij.mapsTo.comp (m_maps hnu))
    have hLa := hLh.analyticAt (ball_mem_nhds (0:ℂ) one_pos)
    have hL0 : L 0=0 := by change A (G.ψ (m (-u) 0))=0; rw [m_zero,neg_neg,hψu,hb]
    have hLd := GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn isOpen_ball hLh hLinj
      (mem_ball_self one_pos)
    have hLo := hLa.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hL0 hLd
    let T := fun w:ℂ=>m v (G.φ (w+c))
    have hT₀ : T 0=0 := by simp [T,v]
    have hTrans : MapsTo (fun w:ℂ=>w+c) ( {w | w+c∈U} ) U := fun _ h=>h
    have hTo : IsOpen {w:ℂ|w+c∈U} := hUo.preimage (continuous_id.add continuous_const)
    have hTm : DifferentiableOn ℂ T {w:ℂ|w+c∈U} := (m_holo hv).comp
      (G.normφ.differentiableOn.comp ((differentiable_id.add_const c).differentiableOn) hTrans)
      (G.normφ.mapsTo.comp hTrans)
    have hTi : InjOn T {w:ℂ|w+c∈U} := (m_inj hv).comp
      (G.normφ.injOn.comp (fun x hx y hy h=>add_right_cancel h) hTrans)
      (G.normφ.mapsTo.comp hTrans)
    have hTdom : (0:ℂ)∈{w:ℂ|w+c∈U} := by simpa
    have hTa := hTm.analyticAt (hTo.mem_nhds hTdom)
    have hTd := GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn hTo hTm hTi hTdom
    have hTo' := hTa.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hT₀ hTd
    let V := fun z:ℂ=>L z^d
    have hVa : AnalyticAt ℂ V 0 := hLa.pow d
    have hV0 : V 0=0 := by simp [V,hL0,zero_pow (by omega : d≠0)]
    have hH_eq : H=T∘V := by funext z; change m v (G.φ (F (G.ψ (m (-u) z))))=m v (G.φ (V z+c)); rw [hF_eq]; rfl
    have hTa' : AnalyticAt ℂ T (V 0) := by rwa [hV0]
    rw [hH_eq,hTa'.analyticOrderAt_comp hVa,hV0,hTo',one_mul,
      show (fun z:ℂ=>V z-0)=V by funext z;simp]
    change analyticOrderAt (L^d) 0=(d:ℕ∞)
    rw [analyticOrderAt_pow hLa,hLo,nsmul_eq_mul,mul_one]
  have hProper (r:ℝ) (hr:0<r) (hr':r<1) : ∃ s<1,∀ z∈D,‖H z‖≤r→‖z‖≤s := by
    obtain ⟨r₁,hr₁,hr₁',hR₁⟩ := m_small_preimage hv hr.le hr'
    have hBproper : ∃ s<1,∀ z∈D,‖B z‖≤max r₁ (1/2)→‖z‖≤s :=
      periodic_basin_proper_radius hd hc ha hfix G
        (show 0<max r₁ (1/2) by positivity) (max_lt hr₁' (by norm_num))
    obtain ⟨r₂,hr₂',hR₂⟩ := hBproper
    obtain ⟨s,hs,hs',hRs⟩ := m_small_preimage hnu (show 0≤max r₂ 0 by positivity)
      (max_lt hr₂' zero_lt_one)
    refine ⟨s,hs',?_⟩
    intro z hz hz'
    apply hRs z hz
    exact (hR₂ (m (-u) z) (m_maps hnu hz)
      ((hR₁ (B (m (-u) z)) (hBm (m_maps hnu hz)) hz').trans (le_max_left _ _))).trans (le_max_left _ _)
  obtain ⟨χ,hχ,hPow⟩ := proper_disk_single_zero_power (by omega : 0<d) hHh hHm hHord hHzero hProper
  have hEq (z:ℂ) (hz:z∈D) : m v (B z)=χ*(m u z)^d := by
    have he := hPow (m u z) (m_maps hu hz)
    change m v (B (m (-u) (m u z)))=χ*(m u z)^d at he
    rwa [m_inv hu hz] at he
  have hB0 : B 0=0 := by change G.φ (F (G.ψ 0))=0; rw [G.ψ0,show F a=a from hfix,G.normφ.map_base]
  have hvχ : -v=χ*(-u)^d := by simpa [hB0] using hEq 0 (mem_ball_self one_pos)
  refine ⟨u,v,χ,hu,hv,hχ,rfl,by rw [hψu];exact hb,hvχ,?_⟩
  intro z hz
  change B z=m (-v) (χ*(m u z)^d)
  rw [←hEq z hz,m_inv hv (hBm hz)]

end GeneralMultibrot.ActualBasinBlaschke
