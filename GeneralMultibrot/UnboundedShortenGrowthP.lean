/- Exponential growth of the logarithmic Schottky bound on the
actual complete hyperbolic plane. The one-disk step is the already
verified Schottky root argument, without adding any axioms. -/
module
public import GeneralMultibrot.UnboundedShortenNearGeodesic
public import GeneralMultibrot.UnboundedDelaySchottky
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real UpperHalfPlane ENNReal
open GeneralMultibrot.UnboundedFiniteOrbitArea
open GeneralMultibrot.ElementarySchottkyConsequences
open GeneralMultibrot.UnboundedDelaySchottky
namespace GeneralMultibrot.UnboundedShorten
set_option maxHeartbeats 1800000
variable [Deg:DynamicsDegree]

lemma halfplane_exists_step {z z':ℍ} {r:ℝ} (hr:0≤r) (h:r≤dist z z'):
    ∃v,dist z v≤r∧dist v z'≤dist z z'-r:=by
  obtain ⟨γ,_,hγ⟩:=exists_geodesic z z'
  have hc:Continuous fun t:unitInterval=>dist z (γ t):=continuous_const.dist γ.continuous
  obtain ⟨t,ht⟩:r∈range fun t:unitInterval=>dist z (γ t):=
    (isPreconnected_range hc).ordConnected.out ⟨0,rfl⟩ ⟨1,rfl⟩ ⟨by simpa using hr,by simpa using h⟩
  exact ⟨γ t,ht.le,by linarith [hγ t]⟩

lemma halfplane_stepP : ∃ A:ℝ,1≤A∧∀g:ℍ→ℂ,Hol g→(∀z,g z≠0∧g z≠1)→
      ∀z z':ℍ,dist z z'≤1/2→P (g z)≤A*P (g z'):=by
  obtain ⟨A,hA,h⟩:=stepP schottky
  refine ⟨A,hA,?_⟩
  intro g hg h01 z z' hz
  have hu:‖ycay z' z‖<1/2:=by
    rw [norm_ycay]
    have hh:=tanh_le (x:=dist z z'/2) (by positivity)
    linarith
  have hh:=h (dk g z') 0 1 one_pos (dk_diff hg z')
    (fun u hu=>by obtain ⟨v,rfl⟩:=exists_chart z' (by simpa using hu);rw [dk_ycay];exact h01 v)
    (ycay z' z) (by simpa using hu)
  rwa [dk_ycay,dk_zero] at hh

lemma halfplane_growthP : ∃ A:ℝ,1≤A∧∀ g:ℍ→ℂ,Hol g→(∀z,g z≠0∧g z≠1)→
    ∀N:ℕ,∀z z':ℍ,dist z z'≤N→P (g z)≤A^N*P (g z'):=by
  obtain ⟨Λ,hΛ,h⟩:=halfplane_stepP (Deg:=Deg)
  have hHalf:∀g:ℍ→ℂ,Hol g→(∀z,g z≠0∧g z≠1)→∀N:ℕ,∀z z':ℍ,
      dist z z'≤(N:ℝ)/2→P (g z)≤Λ^N*P (g z'):=by
    intro g hg h01 N
    induction N with
    | zero=>intro z z' hzz;have he:z=z':=dist_le_zero.1 (by simpa using hzz);simp [he]
    | succ N ih=>
      intro z z' hzz
      by_cases hD:dist z z'≤1/2
      · refine (h g hg h01 z z' hD).trans ?_
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ hΛ (by omega)) ((one_le_P _).trans' (by norm_num))
      · obtain ⟨v,hv,hv'⟩:=halfplane_exists_step (by norm_num:0≤(1:ℝ)/2) (le_of_lt (lt_of_not_ge hD))
        have h1:=h g hg h01 z v hv
        have h2:=ih v z' (by push_cast at hzz;linarith)
        calc _≤Λ*(Λ^N*P (g z')):=h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
          _=Λ^(N+1)*P (g z'):=by rw [pow_succ];ring
  refine ⟨Λ^2,one_le_pow₀ hΛ,?_⟩
  intro g hg hn N z z' hzz
  have hh:=hHalf g hg hn (2*N) z z' (by push_cast;linarith)
  rwa [pow_mul] at hh

lemma P_le_norm_bound {z:ℂ} (hz:z≠0) {R:ℝ} (hR:1≤R) (h:‖z‖≤R):
    P z≤1+Real.log R:=by
  unfold P
  have hh:=Real.log_le_log (norm_pos_iff.2 hz) h
  linarith [max_le (Real.log_nonneg hR) hh]

end GeneralMultibrot.UnboundedShorten
