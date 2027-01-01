/-
Private general-degree Multibrot. A continuous physical plane
map with uniformly bounded actual real derivative off finitely
many circles is globally Lipschitz. Each nonconstant affine
segment meets finitely many circular seams: divide by its
nonzero direction to reduce to a true horizontal line. Apply
the real mean-value bound on each actual interior interval
avoiding those finite times and extend to its endpoints by
continuity, then sum along the original segment. This covers
the sewn cone including the filled origin (radius 0 seam).
-/
module
public import GeneralMultibrot.QCCircularSeams

@[expose] public section
open Set Filter Topology Metric Complex Function
noncomputable section
namespace GeneralMultibrot.ActualFiniteCircularSeams
open GeneralMultibrot.QCCircularSeams
set_option maxHeartbeats 1300000

/-- True derivative bound on an open interval, extended to
the two actual endpoints by continuity. -/
lemma lipschitz_interval_finite_exception {g:ℝ→ℂ}(hg:Continuous g)(K:NNReal)
    (S:Finset ℝ){a b:ℝ}(hab:a≤b)
    (hd:∀t∈Ioo a b,t∉S→DifferentiableAt ℝ g t∧‖deriv g t‖₊≤K):
    dist (g a) (g b)≤(K:ℝ)*(b-a) := by
  classical
  induction S using Finset.induction_on generalizing a b with
  | empty=>
    by_cases he:a=b
    · simp [he]
    have hlt:a<b:=lt_of_le_of_ne hab he
    have hLip:LipschitzOnWith K g (Ioo a b):=
      (convex_Ioo a b).lipschitzOnWith_of_nnNorm_deriv_le
        (fun t ht=>(hd t ht (by simp)).1) (fun t ht=>(hd t ht (by simp)).2)
    have hLip':LipschitzOnWith K g (Icc a b):=by
      have hh:=LipschitzOnWith.closure hg.continuousOn hLip
      rwa [closure_Ioo he] at hh
    simpa [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hab)] using
      hLip'.dist_le_mul a ⟨le_rfl,hab⟩ b ⟨hab,le_rfl⟩
  | @insert c S hc ih=>
    by_cases hc':c∈Ioo a b
    · have h₁:dist (g a) (g c)≤(K:ℝ)*(c-a):=ih hc'.1.le (fun t ht htS=>hd t
        ⟨ht.1,ht.2.trans hc'.2⟩ (by
          rw [Finset.mem_insert,not_or]
          exact ⟨ne_of_lt ht.2,htS⟩))
      have h₂:dist (g c) (g b)≤(K:ℝ)*(b-c):=ih hc'.2.le (fun t ht htS=>hd t
        ⟨hc'.1.trans ht.1,ht.2⟩ (by
          rw [Finset.mem_insert,not_or]
          exact ⟨ne_of_gt ht.1,htS⟩))
      calc
        _≤dist (g a) (g c)+dist (g c) (g b):=dist_triangle _ _ _
        _≤(K:ℝ)*(c-a)+(K:ℝ)*(b-c):=add_le_add h₁ h₂
        _=_:=by ring
    · exact ih hab (fun t ht htS=>hd t ht (by
        rw [Finset.mem_insert,not_or]
        exact ⟨fun he=>hc' (he ▸ ht),htS⟩))

/-- Every nonconstant actual affine segment hits each
physical circle at finitely many actual times. -/
theorem actual_affine_circle_times_finite (x v:ℂ)(hv:v≠0)(r:ℝ):
    {t:ℝ|‖x+(t:ℂ)*v‖=r}.Finite := by
  let a:=x/v
  let T:ℝ→ℝ:=fun t=>a.re+t
  have hT:Injective T:=fun u w h=>add_left_cancel h
  have hFin: {t:ℝ|‖(⟨t,a.im⟩:ℂ)‖=r/‖v‖}.Finite:=
    horizontal_circle_finite a.im (r/‖v‖)
  apply (hFin.preimage hT.injOn).subset
  intro t ht
  have hE:x+(t:ℂ)*v=((⟨a.re+t,a.im⟩:ℂ))*v:=by
    have he:(⟨a.re+t,a.im⟩:ℂ)=a+(t:ℂ):=by apply Complex.ext <;> simp
    rw [he,add_mul,show a*v=x from div_mul_cancel₀ x hv]
  change ‖x+(t:ℂ)*v‖=r at ht
  rw [hE,norm_mul] at ht
  change ‖(⟨a.re+t,a.im⟩:ℂ)‖=r/‖v‖
  exact (eq_div_iff (norm_ne_zero_iff.mpr hv)).mpr ht

/-- True global Lipschitz bound from real differentiability
and derivative norm bounded away from finitely many seam circles.
No bound on a derivative at the sewn points is needed. -/
theorem actual_global_lipschitz_off_finite_circles {f:ℂ→ℂ}(hf:Continuous f)(K:NNReal)
    (S:Finset ℝ)
    (hd:∀z:ℂ,‖z‖∉S→DifferentiableAt ℝ f z∧‖fderiv ℝ f z‖≤(K:ℝ)):
    LipschitzWith K f := by
  classical
  apply LipschitzWith.of_dist_le_mul
  intro x y
  by_cases he:x=y
  · simp [he]
  let v:=y-x
  have hv:v≠0:=sub_ne_zero.mpr (Ne.symm he)
  let γ:ℝ→ℂ:=fun t=>x+(t:ℂ)*v
  have hγ:Continuous γ:=by unfold γ;fun_prop
  have h0:γ 0=x:=by simp [γ]
  have h1:γ 1=y:=by simp [γ,v]
  have hFin:{t:ℝ|‖γ t‖∈S}.Finite:=by
    have hE:{t:ℝ|‖γ t‖∈S}=⋃r:(S:Set ℝ),{t:ℝ|‖γ t‖=r.1}:=by
      ext t;constructor
      · intro ht;exact mem_iUnion.mpr ⟨⟨_,ht⟩,rfl⟩
      · intro ht
        obtain ⟨r,hr⟩:=mem_iUnion.mp ht
        have he:‖γ t‖=r.1:=hr
        change ‖γ t‖∈S
        rw [he];exact r.2
    rw [hE]
    exact finite_iUnion fun r=>actual_affine_circle_times_finite x v hv r.1
  let S':Finset ℝ:=hFin.toFinset
  let K' : NNReal := K*‖v‖₊
  have hDiff (t:ℝ) (ht:t∈Ioo (0:ℝ) 1)(htS:t∉S'):
      DifferentiableAt ℝ (f∘γ) t∧‖deriv (f∘γ) t‖₊≤K' := by
    have htS':‖γ t‖∉S:=by intro hh;exact htS (hFin.mem_toFinset.mpr hh)
    have he := hd (γ t) htS'
    have hvD:HasDerivAt γ v t:=by
      simpa [γ] using ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x:=t)).mul_const v).const_add x
    have hD:=HasFDerivAt.comp_hasDerivAt t he.1.hasFDerivAt hvD
    refine ⟨hD.differentiableAt,?_⟩
    rw [hD.deriv]
    change ‖fderiv ℝ f (γ t) v‖≤(K:ℝ)*‖v‖
    exact ((fderiv ℝ f (γ t)).le_opNorm v).trans (mul_le_mul_of_nonneg_right he.2 (norm_nonneg _))
  have h:=lipschitz_interval_finite_exception (hf.comp hγ) K' S' (show (0:ℝ)≤1 by norm_num) hDiff
  have h':dist (f x) (f y)≤(K:ℝ)*‖y-x‖:=by simpa [Function.comp_apply,h0,h1,K',v] using h
  simpa only [norm_sub_rev,dist_eq_norm] using h'

end GeneralMultibrot.ActualFiniteCircularSeams
