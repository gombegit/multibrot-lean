/- Uniform finite rational divided differences for the square coordinate.
The constants depend only on the fixed degree and its real pole polynomial. -/
module
public import GeneralMultibrot.SatelliteRootModelRemainder
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Polynomial
open scoped Real UpperHalfPlane
namespace GeneralMultibrot.SatelliteTwoCoords

noncomputable def kernelSum (s:Multiset ℂ)(a b:ℂ→ℂ)(q:ℂ) : ℂ :=
  (s.map fun v=>a v/(q-b v)).sum

lemma kernelSum_point_bound (s:Multiset ℂ)(a b:ℂ→ℂ){A B:ℝ}
    (hB:0≤B)(ha:∀ v∈s,‖a v‖≤A)(hb:∀ v∈s,‖b v‖≤B)
    {q:ℂ}(hq:2*B+1≤‖q‖) :
    ‖kernelSum s a b q‖≤(s.card:ℝ)*(2*A/‖q‖) := by
  unfold kernelSum
  refine (norm_multiset_sum_le _).trans ?_
  have hs := Multiset.sum_le_card_nsmul
    ((s.map fun v=>a v/(q-b v)).map norm) (2*A/‖q‖) (fun r hr=>by
      obtain ⟨w,hw,rfl⟩:=Multiset.mem_map.1 hr
      obtain ⟨v,hv,rfl⟩:=Multiset.mem_map.1 hw
      exact rational_kernel_point_bound hB (ha v hv) (hb v hv) hq)
  simpa [Multiset.card_map,nsmul_eq_mul] using hs

lemma kernelSum_difference_bound (s:Multiset ℂ)(a b:ℂ→ℂ){A B:ℝ}
    (hB:0≤B)(ha:∀ v∈s,‖a v‖≤A)(hb:∀ v∈s,‖b v‖≤B)
    {q p:ℂ}(hq:2*B+1≤‖q‖)(hp:2*B+1≤‖p‖) :
    ‖kernelSum s a b q-kernelSum s a b p‖≤
      (s.card:ℝ)*(4*A*‖q-p‖/(‖q‖*‖p‖)) := by
  unfold kernelSum
  rw [←Multiset.sum_map_sub]
  refine (norm_multiset_sum_le _).trans ?_
  have hs := Multiset.sum_le_card_nsmul
    ((s.map fun v=>a v/(q-b v)-a v/(p-b v)).map norm)
    (4*A*‖q-p‖/(‖q‖*‖p‖)) (fun r hr=>by
      obtain ⟨w,hw,rfl⟩:=Multiset.mem_map.1 hr
      obtain ⟨v,hv,rfl⟩:=Multiset.mem_map.1 hw
      exact rational_kernel_difference_bound hB (ha v hv) (hb v hv) hq hp)
  simpa [Multiset.card_map,nsmul_eq_mul] using hs

theorem squareRemainder_divided_difference (d:ℕ) :
    ∃ B C:ℝ,1≤B ∧ 0<C ∧ ∀ q p:ℂ,B≤‖q‖→B≤‖p‖→
      ‖squareRemainder d q-squareRemainder d p‖≤C*‖q-p‖/(‖q‖*‖p‖) := by
  classical
  let s := (modelDen d).roots
  have hfin : (↑s.toFinset:Set ℂ).Finite := s.toFinset.finite_toSet
  obtain ⟨M₀,hM₀⟩ := (hfin.image (fun b:ℂ=>b^2)).isBounded.exists_norm_le
  obtain ⟨M₁,hM₁⟩ := (hfin.image (fun b:ℂ=>b^2+1)).isBounded.exists_norm_le
  obtain ⟨M₂,hM₂⟩ := (hfin.image (fun b:ℂ=>(b^2+1)*b^2)).isBounded.exists_norm_le
  let B := max 0 M₀
  let M := max 1 (max M₁ M₂)
  let K := (s.card:ℝ)*(2*M)
  have hB : 0≤B := le_max_left _ _
  have hM : 1≤M := le_max_left _ _
  have hK : 0≤K := by dsimp [K];positivity
  have hb : ∀ b∈s,‖b^2‖≤B := fun b hb=>(hM₀ _ ⟨b,Multiset.mem_toFinset.2 hb,rfl⟩).trans (le_max_right _ _)
  have ha₁ : ∀ b∈s,‖b^2+1‖≤M := fun b hb=>(hM₁ _ ⟨b,Multiset.mem_toFinset.2 hb,rfl⟩).trans ((le_max_left M₁ M₂).trans (le_max_right _ _))
  have ha₂ : ∀ b∈s,‖(b^2+1)*b^2‖≤M := fun b hb=>(hM₂ _ ⟨b,Multiset.mem_toFinset.2 hb,rfl⟩).trans ((le_max_right M₁ M₂).trans (le_max_right _ _))
  let C := 1+4*K+2*K*(‖poleMass d‖+K)+2*K*K
  refine ⟨2*B+1,C,by linarith,by dsimp [C];positivity,?_⟩
  intro q p hq hp
  have hq1 : 1≤‖q‖ := by linarith
  have hp1 : 1≤‖p‖ := by linarith
  have Sbound : ∀ z:ℂ,2*B+1≤‖z‖→‖poleKernel d z‖≤K := by
    intro z hz
    have hz1 : 1≤‖z‖ := by linarith
    have h := kernelSum_point_bound s (fun b=>b^2+1) (fun b=>b^2) hB ha₁ hb hz
    change ‖poleKernel d z‖≤(s.card:ℝ)*(2*M/‖z‖) at h
    refine h.trans ?_
    dsimp [K]
    gcongr
    exact div_le_self (by positivity) hz1
  have Tbound : ∀ z:ℂ,2*B+1≤‖z‖→‖poleMoment d z‖≤K := by
    intro z hz
    have hz1 : 1≤‖z‖ := by linarith
    have h:=kernelSum_point_bound s (fun b=>(b^2+1)*b^2) (fun b=>b^2) hB ha₂ hb hz
    change ‖poleMoment d z‖≤(s.card:ℝ)*(2*M/‖z‖) at h
    refine h.trans ?_
    dsimp [K]
    gcongr
    exact div_le_self (by positivity) hz1
  let V := ‖q-p‖/(‖q‖*‖p‖)
  have hV : 0≤V:=by dsimp [V];positivity
  have hs : ‖poleKernel d q-poleKernel d p‖≤2*K*V := by
    have h:=kernelSum_difference_bound s (fun b=>b^2+1) (fun b=>b^2) hB ha₁ hb hq hp
    change ‖poleKernel d q-poleKernel d p‖≤(s.card:ℝ)*(4*M*‖q-p‖/(‖q‖*‖p‖)) at h
    refine h.trans_eq ?_
    dsimp [K,V];ring
  have ht : ‖poleMoment d q-poleMoment d p‖≤2*K*V := by
    have h:=kernelSum_difference_bound s (fun b=>(b^2+1)*b^2) (fun b=>b^2) hB ha₂ hb hq hp
    change ‖poleMoment d q-poleMoment d p‖≤(s.card:ℝ)*(4*M*‖q-p‖/(‖q‖*‖p‖)) at h
    refine h.trans_eq ?_
    dsimp [K,V];ring
  have he : squareRemainder d q-squareRemainder d p=
      -2*(poleMoment d q-poleMoment d p)+
      (poleKernel d q-poleKernel d p)*(poleMass d+poleMoment d q)+
      poleKernel d p*(poleMoment d q-poleMoment d p) := by unfold squareRemainder;ring
  rw [he]
  calc
    _ ≤ ‖-2*(poleMoment d q-poleMoment d p)+(poleKernel d q-poleKernel d p)*(poleMass d+poleMoment d q)‖+
      ‖poleKernel d p*(poleMoment d q-poleMoment d p)‖ := norm_add_le _ _
    _ ≤ ‖-2*(poleMoment d q-poleMoment d p)‖+
      ‖(poleKernel d q-poleKernel d p)*(poleMass d+poleMoment d q)‖+
      ‖poleKernel d p*(poleMoment d q-poleMoment d p)‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ 2*(2*K*V)+(2*K*V)*(‖poleMass d‖+K)+K*(2*K*V) := by
      rw [norm_mul,norm_mul,norm_mul,show ‖(-2:ℂ)‖=2 by norm_num]
      gcongr
      exact (norm_add_le _ _).trans (add_le_add le_rfl (Tbound q hq))
      exact Sbound p hp
    _ ≤ C*‖q-p‖/(‖q‖*‖p‖) := by
      rw [mul_div_assoc]
      change _≤C*V
      dsimp [C]
      nlinarith

end GeneralMultibrot.SatelliteTwoCoords
