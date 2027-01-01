/-
Degree-independent backward critical-value sector chain.

The actual raw capture certificates enter only after the genuine raw-core
side has been derived at a given backward level. Reverse induction then
gives earlier critical-value exclusion, the actual compactly nested
critical-value source, the univalent tail, and the critical-zero return.
The certificates are the finite physical tube/disk containment and
avoidance conditions, not a presumed polynomial-like restriction.
-/
module
public import GeneralMultibrot.ActualValuePhaseRawCore
public import GeneralMultibrot.ActualCriticalValuePullZero
public import GeneralMultibrot.ActualFilledTargetPullback
@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.ActualValuePhaseRawCore
open GeneralMultibrot.ActualCriticalValuePullZero
open GeneralMultibrot.ActualFilledTargetPullback
open GeneralMultibrot.LittleReturnGeometry
open Classical
namespace GeneralMultibrot.ActualBackwardSectorChain

set_option maxHeartbeats 1500000

noncomputable def backwardSource (d : ℕ) (c : ℂ) (n k : ℕ) (V : Set ℂ) (y : ℂ) : Set ℂ :=
  connectedComponentIn (((criticalIter d c)^[n-k]) ⁻¹' V) ((criticalIter d c)^[k] y)

/-- Exact actual forward image between two backward marked components. -/
theorem backwardSource_image {d n k : ℕ} (hd : 2≤d) (c y : ℂ)
    {V : Set ℂ} (hVo : IsOpen V) (hVb : Bornology.IsBounded V)
    (hFix : (criticalIter d c)^[n] y=y) (hyV : y∈V)
    (i : ℕ) (hki : k+i≤n) :
    (criticalIter d c)^[i] '' backwardSource d c n k V y =
      backwardSource d c n (k+i) V y := by
  let f := criticalIter d c
  have hval : f^[n-k] (f^[k] y)∈V := by
    rw [← iterate_add_apply,Nat.sub_add_cancel (by omega : k≤n),hFix]; exact hyV
  have he := phase_image_component (n:=n-k) (i:=i) hd c (by omega) hVo hVb hval
  have hIdx : n-k-i=n-(k+i) := by omega
  have hbase : f^[i] (f^[k] y)=f^[k+i] y := by rw [← iterate_add_apply,Nat.add_comm]
  rw [hIdx] at he
  change f^[i] '' connectedComponentIn (f^[n-k] ⁻¹' V) (f^[k] y) =
    connectedComponentIn (f^[n-(k+i)] ⁻¹' V) (f^[k+i] y)
  rwa [← hbase]

/-- The reverse-chain step: actual exclusion of c from all later
    components implies all earlier noncritical phases of this component,
    so the actual raw core is connected. -/
theorem backward_raw_core_connected {d n k : ℕ} (hd : 2≤d) (c y : ℂ)
    {V R : Set ℂ} (hVo : IsOpen V) (hVc : IsPreconnected V)
    (hVb : Bornology.IsBounded V) (hVf : IsPreconnected Vᶜ)
    (hFix : (criticalIter d c)^[n] y=y) (hyV : y∈V)
    (hk : k<n) (hLater : ∀ j,k<j → j<n → c∉backwardSource d c n j V y)
    (hRo : IsOpen R) (hRc : IsPreconnected R) (hcR : c∈R) (hRV : R⊆V) :
    IsPreconnected (backwardSource d c n k V y ∩ (((criticalIter d c)^[n-k]) ⁻¹' R)) := by
  let f := criticalIter d c
  have hval : f^[n-k] (f^[k] y)∈V := by
    rw [← iterate_add_apply,Nat.sub_add_cancel hk.le,hFix]; exact hyV
  have hAvoid : ∀ z∈backwardSource d c n k V y,
      ∀ i<n-k-1, f^[i] z≠0 := by
    intro z hz i hi he
    have him := backwardSource_image (n:=n) (k:=k) hd c y hVo hVb hFix hyV (i+1) (by omega)
    have hcim : c∈f^[i+1] '' backwardSource d c n k V y := by
      refine ⟨z,hz,?_⟩
      rw [iterate_succ_apply',he]
      exact PolynomialCovering.criticalIter_zero (by omega : 0<d) c
    rw [him] at hcim
    exact hLater (k+(i+1)) (by omega) (by omega) hcim
  exact value_phase_raw_core_connected hd c (by omega) hVo hVc hVb hVf hval
    hAvoid hRo hRc hcR hRV

/-- If a connected raw core avoids the physical ray cut and contains an
    actual sample in a specified side, the whole core is in that side.
    This is used before any strip/disk capture conclusion. -/
theorem raw_core_in_sampled_side {F : ℂ→ℂ} {W R Q : Set ℂ} {a z : ℂ}
    (hCon : IsPreconnected (W ∩ F ⁻¹' R))
    (hAvoid : ∀ w∈Q,F w∉R)
    (hz : z∈W∩F ⁻¹' R) (hzSide : z∈connectedComponentIn Qᶜ a) :
    W∩F ⁻¹' R⊆connectedComponentIn Qᶜ a := by
  have hh : W ∩ F ⁻¹' R⊆Qᶜ := by
    intro w hw hwQ
    exact hAvoid w hwQ hw.2
  have h := hCon.subset_connectedComponentIn hz hh
  rwa [← connectedComponentIn_eq hzSide] at h

/-- Genuine reverse-marked-sector induction. The finite raw capture
    certificates are separate hypotheses and are used only after the
    corresponding raw-core side has been proved. -/
theorem actual_backward_sector_chain {d n : ℕ} (hd : 2≤d) (c y : ℂ) (hn : 0<n)
    {D N Q R P C' : Set ℂ} {ρ cap : ℝ} {a b : ℂ}
    (hFill : RawFill D N y ρ) (hcap : 0<cap)
    (hVC : target N y⊆{z : ℂ | greenPotential d c z<cap})
    (hFix : (criticalIter d c)^[n] y=y)
    (hRo : IsOpen R) (hRc : IsPreconnected R) (hcR : c∈R) (hRD : R⊆D)
    (hCutAvoid : ∀ k<n,∀ w∈Q,(criticalIter d c)^[n-k] w∉R)
    (hSample₀ : ∃ z∈backwardSource d c n 0 (target N y) y ∩ (((criticalIter d c)^[n]) ⁻¹' R),
      z∈connectedComponentIn Qᶜ a)
    (hSampleEarlier : ∀ k,0<k → k<n →
      ∃ z∈backwardSource d c n k (target N y) y ∩ (((criticalIter d c)^[n-k]) ⁻¹' R),
        z∈connectedComponentIn Qᶜ b)
    (hP : IsPreconnected P) (hcP : c∈P)
    (hPHigh : ∃ p∈P,cap≤greenPotential d c p)
    (hEarlierCapture : ∀ k,0<k → k<n →
      backwardSource d c n k (target N y) y ∩ (((criticalIter d c)^[n-k]) ⁻¹' R)⊆
        connectedComponentIn Qᶜ b →
      ∀ z∈P, z∈backwardSource d c n k (target N y) y → (criticalIter d c)^[n-k] z∉D)
    (hC : IsClosed C') (hCD : C'⊆D)
    (hFinalCapture :
      backwardSource d c n 0 (target N y) y ∩ (((criticalIter d c)^[n]) ⁻¹' R)⊆
        connectedComponentIn Qᶜ a →
      ∀ z∈backwardSource d c n 0 (target N y) y, (criticalIter d c)^[n] z∈D → z∈C') :
    (∀ k,0<k → k<n → c∉backwardSource d c n k (target N y) y) ∧
    closure (backwardSource d c n 0 (target N y) y)⊆target N y ∧
    InjOn ((criticalIter d c)^[n-1]) (backwardSource d c n 0 (target N y) y) := by
  let V := target N y
  let W := fun k => backwardSource d c n k V y
  have hVo := hFill.target_open
  have hVc : IsPreconnected V := isPreconnected_connectedComponentIn
  have hVb := hFill.target_bounded
  have hVf := hFill.target_full
  have hyV : y∈V := hFill.raw_subset_target hFill.root
  have hRV : R⊆V := hRD.trans hFill.raw_subset_target
  have hNoHigh : ∀ k<n,∀ z∈W k, greenPotential d c z<cap := by
    intro k hk z hz
    have hWsub : W k ⊆ ((criticalIter d c)^[n-k]) ⁻¹' V := connectedComponentIn_subset _ _
    have hh := hVC (hWsub hz)
    change greenPotential d c ((criticalIter d c)^[n-k] z)<cap at hh
    rw [greenPotential_iterate d hd] at hh
    have hmul : (1:ℝ)≤(d:ℝ)^(n-k) := one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))
    exact ((le_mul_of_one_le_left (greenPotential_nonneg d hd c z) hmul).trans_lt hh)
  have ex : ∀ m,0<m → m<n → c∉W (n-m) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm0 hmn
      let k := n-m
      have hk0 : 0<k := by dsimp [k]; omega
      have hkn : k<n := by dsimp [k]; omega
      have hLater : ∀ j,k<j → j<n → c∉W j := by
        intro j hkj hj
        have hj0 : 0<n-j := by omega
        have hjm : n-j<m := by dsimp [k] at hkj; omega
        have h := ih (n-j) hjm hj0 (by omega)
        rwa [show n-(n-j)=j by omega] at h
      have hCore := backward_raw_core_connected hd c y hVo hVc hVb hVf hFix hyV hkn
        hLater hRo hRc hcR hRV
      obtain ⟨z,hz,hzSide⟩ := hSampleEarlier k hk0 hkn
      have hSide := raw_core_in_sampled_side hCore (hCutAvoid k hkn) hz hzSide
      have hAvoid := hEarlierCapture k hk0 hkn hSide
      intro hcW
      have hcW' : c∈W k := hcW
      have hPW := hFill.pullback_stay
        (return_continuous d c (n-k)) hP hAvoid hcP hcW'
      obtain ⟨p,hp,hpHigh⟩ := hPHigh
      exact not_lt_of_ge hpHigh (hNoHigh k hkn p (hPW hp))
  have hEarlier : ∀ k,0<k → k<n → c∉W k := by
    intro k hk hkn
    have h := ex (n-k) (by omega) (by omega)
    rwa [show n-(n-k)=k by omega] at h
  have hLater₀ : ∀ j,0<j → j<n → c∉W j := hEarlier
  have hCore₀ := backward_raw_core_connected hd c y hVo hVc hVb hVf hFix hyV hn
    hLater₀ hRo hRc hcR hRV
  obtain ⟨z,hz,hzSide⟩ := hSample₀
  have hSide₀ := raw_core_in_sampled_side hCore₀ (hCutAvoid 0 hn) hz hzSide
  have hCapture₀ := hFinalCapture hSide₀
  have hWb : Bornology.IsBounded (W 0) :=
    (iterate_preimage_bounded hd c n hVb).subset (connectedComponentIn_subset _ _)
  have hNest₀ := hFill.pullback_closure_in (return_continuous d c n) hWb hC hCD hCapture₀
  have hAvoid₀ : ∀ z∈W 0,∀ i<n-1,(criticalIter d c)^[i] z≠0 := by
    intro z hz i hi he
    have hImage := backwardSource_image (n:=n) (k:=0) hd c y hVo hVb hFix hyV (i+1) (by omega)
    have hcim : c∈((criticalIter d c)^[i+1]) '' W 0 := by
      refine ⟨z,hz,?_⟩
      rw [iterate_succ_apply',he]
      exact PolynomialCovering.criticalIter_zero (by omega : 0<d) c
    rw [hImage,Nat.zero_add] at hcim
    exact hEarlier (i+1) (by omega) (by omega) hcim
  have hyF : (criticalIter d c)^[n] y∈V := hFix.symm ▸ hyV
  have hInj₀ := value_phase_tail_injective hd c hn hVo hVb hVf hyF hAvoid₀
  exact ⟨hEarlier,hNest₀,hInj₀⟩

end GeneralMultibrot.ActualBackwardSectorChain
