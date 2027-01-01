/- The physical Π region for all conformal unit marks: the designated
root lower-defect estimate is retained and extra co-roots are excluded
for navigation only. -/
module
public import GeneralMultibrot.UnboundedMovingActualSatFunction
public import GeneralMultibrot.UnboundedActualParentCapMark
@[expose] public section
noncomputable section
open Set Metric Filter Topology Complex Function
open GeneralMultibrot.UnboundedMovingActualSatFunction GeneralMultibrot.UnboundedMovingMarkedLog
open GeneralMultibrot.UnboundedParentLocalInverse GeneralMultibrot.UnboundedParameterChart
namespace GeneralMultibrot.UnboundedMovingActualPi
set_option maxHeartbeats 1000000

def Pi (m:ℕ)(a:ℝ)(η:ℂ)(δ:ℝ):Set ℂ:=
  {w:ℂ|‖w‖<1∧∀u:ℂ,u^m=1→δ/4≤‖w-u‖}∪ball η (a*δ^2)

lemma attachment_sep {m q:ℕ}(hm:0<m)(hq:2≤q){η:ℂ}(hη:‖η‖=1)(hPrim:IsPrimitiveRoot (η^m) q):
    ∀u:ℂ,u^m=1→1/((m:ℝ)*(q:ℝ))≤‖η-u‖:=by
  intro u hu
  have huN:=Complex.norm_eq_one_of_pow_eq_one hu hm.ne'
  have hPow:η^(m*q)=1:=by rw [pow_mul,hPrim.pow_eq_one]
  have hUPow:u^(m*q)=1:=by rw [pow_mul,hu,one_pow]
  have hne:η≠u:=by
    intro h
    have hh:=hPrim.dvd_of_pow_eq_one 1 (by rw [h,hu,one_pow])
    exact (by omega:¬q≤1) (Nat.le_of_dvd one_pos hh)
  by_contra! h
  have h':‖η-u‖<1/((m*q:ℕ):ℝ):=by simpa [Nat.cast_mul] using h
  exact hne (unit_roots_eq_of_close (Nat.mul_pos hm (by omega)) hPow hUPow hη huN h')

lemma radial_dist {η u:ℂ}(hη:‖η‖=1)(hu:‖u‖=1){t δ:ℝ}(ht:0≤t)(ht1:t≤1)(hδ:0<δ)(hδ1:δ≤1)(hsep:δ≤‖η-u‖):
    δ/4≤‖(t:ℂ)*η-u‖:=by
  have hN:‖(t:ℂ)*η‖=t:=by rw [norm_mul,norm_real,Real.norm_of_nonneg ht,hη,mul_one]
  by_cases h:δ/2≤1-t
  · have ht:=norm_sub_norm_le u ((t:ℂ)*η)
    rw [hu,hN,norm_sub_rev] at ht
    linarith
  · have hD:‖η-(t:ℂ)*η‖=1-t:=by
      rw [show η-(t:ℂ)*η=((1-t:ℝ):ℂ)*η by push_cast;ring,norm_mul,norm_real,Real.norm_of_nonneg (by linarith),hη,mul_one]
    have hh:=norm_add_le (η-(t:ℂ)*η) ((t:ℂ)*η-u)
    rw [sub_add_sub_cancel,hD] at hh
    linarith

lemma radial_mem {m:ℕ}(hm:0<m){η:ℂ}(hη:‖η‖=1){a δ t:ℝ}(hδ:0<δ)(hδ1:δ≤1)
    (hsep:∀u:ℂ,u^m=1→δ≤‖η-u‖)(ht:0≤t)(ht1:t<1): (t:ℂ)*η∈Pi m a η δ:=by
  left
  refine ⟨by rw [norm_mul,norm_real,Real.norm_of_nonneg ht,hη,mul_one];exact ht1,?_⟩
  intro u hu
  exact radial_dist hη (Complex.norm_eq_one_of_pow_eq_one hu hm.ne') ht ht1.le hδ hδ1 (hsep u hu)

lemma Pi_bounds {m:ℕ}{a e δ:ℝ}{η w:ℂ}(hη:‖η‖=1)(ha:0<a)(ha1:a≤1/4)(hae:a≤e/2)(he:0<e)(hδ:0<δ)(hδ1:δ≤1)
    (hsep:∀u:ℂ,u^m=1→δ≤‖η-u‖)(hw:w∈Pi m a η δ):
    ‖w‖<1+e/2∧∀u:ℂ,u^m=1→δ/4≤‖w-u‖:=by
  rcases hw with h|h
  · exact ⟨by linarith [h.1],h.2⟩
  · have hN:=mem_ball_iff_norm.1 h
    have h1:=norm_add_le η (w-η)
    rw [show η+(w-η)=w by ring,hη] at h1
    have hδsq:δ^2≤δ:=by nlinarith
    have hδa:a*δ^2≤δ/4:=by nlinarith
    have hδe:a*δ^2≤e/2:=by nlinarith
    refine ⟨by linarith,?_⟩
    intro u hu
    have htri:=norm_sub_le (η-w) (u-w)
    rw [show η-w-(u-w)=η-u by ring,norm_sub_rev η w,norm_sub_rev u w] at htri
    linarith [hsep u hu]

/-- True uniform physical defect and navigation domain on the same
all-degree Π region. -/
theorem actual_pi_deficit {d:ℕ}(hd:2≤d){e e' C cV:ℝ}(he:0<e)(he':0<e')(hee:e'≤e)(hC:1≤C)(hV:0<cV):
    ∃ a:ℝ,0<a∧a≤1/4∧a≤e'/2∧
    ∀ p k:ℕ,2≤k→∀ζ:ℂ,‖ζ‖=1→∀Ψ Z B:ℂ→ℂ,MarkLog d p k e C ζ Ψ Z B→
    (∀w:ℂ,‖w‖≤1→cV*(1-w.re)≤(Z w).re)→∀η:ℂ,‖η‖=1→∀δ:ℝ,0<δ→δ≤1→
    (∀u:ℂ,u^(d-1)=1→δ≤‖η-u‖)→∀w∈Pi (d-1) a η δ,
    ‖w‖<1+e'/2∧(∀u:ℂ,u^(d-1)=1→δ/4≤‖w-u‖)∧
      a*δ^2/(k:ℝ)≤1-(‖cycleMultiplier d (Ψ w) (B w) p‖^k)⁻¹:=by
  obtain ⟨c8,hc8,hc8e,hDef⟩:=buffered_deficit hd he hC hV
  let a:=min c8 (min (1/4:ℝ) (e'/2))
  have ha:0<a:=by unfold a;positivity
  have ha8:a≤c8:=min_le_left _ _
  have ha1:a≤1/4:=(min_le_right _ _).trans (min_le_left _ _)
  have hae:a≤e'/2:=(min_le_right _ _).trans (min_le_right _ _)
  refine ⟨a,ha,ha1,hae,?_⟩
  intro p k hk ζ hζ Ψ Z B hM hLower η hη δ hδ hδ1 hsep w hw
  have hb:=Pi_bounds hη ha ha1 hae he' hδ hδ1 hsep hw
  have hsep1:δ≤‖1-η‖:=by rw [norm_sub_rev];exact hsep 1 (one_pow _)
  have hwOld:(‖w‖<1∧δ/4≤‖1-w‖)∨w∈ball η (c8*δ^2):=by
    rcases hw with h|h
    · exact Or.inl ⟨h.1,by rw [norm_sub_rev];exact h.2 1 (one_pow _)⟩
    · exact Or.inr (ball_subset_ball (by gcongr) h)
  have hh:=(hDef p k hk ζ hζ Ψ Z B hM hLower η hη δ hδ hδ1 hsep1 w hwOld).2.2
  refine ⟨hb.1,hb.2,?_⟩
  exact (show a*δ^2/(k:ℝ)≤c8*δ^2/k by gcongr).trans hh

end GeneralMultibrot.UnboundedMovingActualPi
