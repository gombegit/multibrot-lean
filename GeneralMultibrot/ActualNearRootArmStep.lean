/- General-degree genuine half-disk step on a near-root dynamic arm.
All marked points are actual critical orbit points and the other
endpoint is the actual external ray of sufficiently positive height. -/
module
public import GeneralMultibrot.ActualMotionFamilyShort
public import GeneralMultibrot.ActualL41CrossRootMotion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped unitInterval Real
open GeneralMultibrot.ActualOrbitHighRayMotion GeneralMultibrot.ActualLogRayDepth
open GeneralMultibrot.ActualDynamicalBoettcher
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1800000

def criticalPrefixSet (d:ℕ)(c:ℂ)(N:ℕ):Set ℂ:=
  range fun i:Fin N=>orbitPoint d c 0 i

lemma criticalPrefixSet_finite (d:ℕ)(c:ℂ)(N:ℕ):(criticalPrefixSet d c N).Finite:=finite_range _
lemma criticalPrefixSet_nonempty (d:ℕ)(c:ℂ){N:ℕ}(hN:0<N):(criticalPrefixSet d c N).Nonempty:=
  ⟨_,⟨⟨0,hN⟩,rfl⟩⟩

lemma criticalPrefixSet_motion {d N:ℕ}{c c':ℂ}(H:ℂ≃ₜℂ)
    (hM:∀ i<N,H (orbitPoint d c 0 i)=orbitPoint d c' 0 i):
    H '' criticalPrefixSet d c N=criticalPrefixSet d c' N:=by
  rw [criticalPrefixSet,criticalPrefixSet,←range_comp];congr 1;funext i;exact hM i i.isLt

structure NearRootArm (d:ℕ)(hd:2≤d)(Ψ:ℂ→ℂ)(ε:ℝ)(N:ℕ)(h:ℝ)(ζ:ℂ)(r₀:ℝ)
    (F:ℝ→unitInterval→ℂ):Prop where
  holo:DifferentiableOn ℂ Ψ (ball 0 (1+ε))
  orbitDistinct:∀μ:ℂ,μ≠0 → ‖μ‖<1+ε → InjOn (fun i:ℕ=>orbitPoint d (Ψ μ) 0 i) (Iic N)
  escapeBound:∀μ:ℂ,μ≠0 → ‖μ‖<1+ε → greenPotential d (Ψ μ) 0<h/(d:ℝ)^N
  rayHigh:h<ζ.re
  joint:ContinuousOn (fun p:ℝ × unitInterval=>F p.1 p.2) (Icc r₀ 1 ×ˢ univ)
  start:∀a∈Icc r₀ 1,F a 0=orbitPoint d (Ψ a) 0 N
  finish:∀a∈Icc r₀ 1,F a 1=logRay d hd (Ψ a) ζ
  avoid:∀a∈Icc r₀ 1,∀t,F a t∉criticalPrefixSet d (Ψ a) N

def NearRootArm.shortAt (d N:ℕ)(Ψ:ℂ→ℂ)(F:ℝ→unitInterval→ℂ)(a ℓ:ℝ):Prop:=
  Cls (criticalPrefixSet d (Ψ a) N)ᶜ (ed (criticalPrefixSet d (Ψ a) N)) (F a) ℓ

theorem actual_near_root_arm_step :
    ∃ C:ℝ,1≤C∧∀ {d N:ℕ}(hd:2≤d)(hN:0<N){Ψ:ℂ→ℂ}{ε h:ℝ}{ζ:ℂ}{r₀:ℝ}
      (F:ℝ→unitInterval→ℂ),0<ε→1/2≤r₀→NearRootArm d hd Ψ ε N h ζ r₀ F→
      ∀ a b:ℝ,a∈Icc r₀ 1→b∈Icc r₀ 1→a≤b→b-a≤min (1/2) (1+ε-a)/2→
      ∀ ℓ,0≤ℓ→(NearRootArm.shortAt d N Ψ F a ℓ→NearRootArm.shortAt d N Ψ F b (C*(1+ℓ)))∧
                (NearRootArm.shortAt d N Ψ F b ℓ→NearRootArm.shortAt d N Ψ F a (C*(1+ℓ))):=by
  obtain ⟨C,hC,hTr⟩:=actual_motion_family_short
  refine ⟨C,hC,?_⟩
  intro d N hd hN Ψ ε h ζ r₀ F hε hr₀ A a b ha hb hab hgap ℓ hℓ
  let R:=min (1/2:ℝ) (1+ε-a)
  have hR:0<R:=lt_min (by norm_num) (by linarith [ha.2])
  have hRa:R≤a:=(min_le_left _ _).trans (hr₀.trans ha.1)
  have hRT:R≤1+ε-a:=min_le_right _ _
  let μ:ℂ→ℂ:=fun t=>(a:ℂ)+(R:ℂ)*t
  have hμ (t:ℂ)(ht:t∈ball (0:ℂ) 1):μ t≠0∧‖μ t‖<1+ε:=by
    have ht':‖t‖<1:=mem_ball_zero_iff.1 ht
    have ha0:0≤a:=by linarith [ha.1]
    constructor
    · intro he
      have he':(a:ℂ)=-(R:ℂ)*t:=by dsimp [μ] at he;linear_combination he
      have hNorm:=congrArg norm he'
      rw [Complex.norm_real,Real.norm_of_nonneg ha0,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg hR.le] at hNorm
      nlinarith [mul_pos hR (show 0<1-‖t‖ by linarith)]
    · dsimp [μ]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg ha0,Real.norm_of_nonneg hR.le]
      nlinarith [mul_pos hR (show 0<1-‖t‖ by linarith)]
  have hD:DifferentiableOn ℂ (Ψ∘μ) (ball 0 1):=A.holo.comp (by dsimp [μ];fun_prop)
    (fun t ht=>mem_ball_zero_iff.2 (hμ t ht).2)
  obtain ⟨M,hM,hRay⟩:=actual_orbit_high_ray_motion hd hD N h
    (fun t ht=>A.orbitDistinct _ (hμ t ht).1 (hμ t ht).2)
    (fun t ht=>A.escapeBound _ (hμ t ht).1 (hμ t ht).2)
  have hμ0:μ 0=(a:ℂ):=by simp [μ]
  let m:unitInterval→ℂ:=fun t=>(((t:ℝ)*(b-a)/R:ℝ):ℂ)
  let v:unitInterval→ℝ:=fun t=>a+(t:ℝ)*(b-a)
  have hv (t:unitInterval):v t∈Icc r₀ 1:=by
    refine ⟨?_,?_⟩ <;> dsimp [v] <;> nlinarith [t.property.1,t.property.2,ha.1,hb.2]
  have hv0:v 0=a:=by simp [v]
  have hv1:v 1=b:=by simp [v]
  have hm0:m 0=0:=by simp [m]
  have hmN (t:unitInterval):‖m t‖≤1/2:=by
    have ht0:0≤(t:ℝ)*(b-a)/R:=div_nonneg (mul_nonneg t.property.1 (sub_nonneg.2 hab)) hR.le
    dsimp only [m]
    rw [Complex.norm_real,Real.norm_of_nonneg ht0,div_le_iff₀ hR]
    nlinarith [mul_nonneg (sub_nonneg.2 hab) (show 0≤1-(t:ℝ) by linarith [t.property.2])]
  have hmD (t:unitInterval):m t∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 ((hmN t).trans_lt (by norm_num))
  have hmC:Continuous m:=by dsimp [m];fun_prop
  have hμm (t:unitInterval):μ (m t)=(v t:ℂ):=by
    dsimp [μ,m,v];push_cast
    have hR':(R:ℂ)≠0:=by exact_mod_cast hR.ne'
    field_simp
  have hMa (t:unitInterval)(i:ℕ)(hi:i≤N):
      M.H (m t) (orbitPoint d (Ψ a) 0 i)=orbitPoint d (Ψ (v t)) 0 i:=by
    have h1:=hM _ (hmD t) i hi
    simpa only [Function.comp_apply,hμ0,hμm] using h1
  have hRayA (t:unitInterval):M.H (m t) (logRay d hd (Ψ a) ζ)=logRay d hd (Ψ (v t)) ζ:=by
    have h1:=hRay _ (hmD t) ζ A.rayHigh
    simpa only [Function.comp_apply,hμ0,hμm] using h1
  have hE (t:unitInterval):M.H (m t) '' criticalPrefixSet d (Ψ a) N=
      criticalPrefixSet d (Ψ (v t)) N:=criticalPrefixSet_motion _ (fun i hi=>hMa t i hi.le)
  let J:unitInterval × unitInterval→ℂ:=fun p=>F (v p.1) p.2
  have hJC:Continuous J:=A.joint.comp_continuous (f:=fun p:unitInterval × unitInterval=>(v p.1,p.2))
    (by dsimp [v];fun_prop) (fun p=>⟨hv p.1,mem_univ _⟩)
  have hStart (t:unitInterval):J (t,0)=M.H (m t) (orbitPoint d (Ψ a) 0 N):=by
    dsimp [J];rw [A.start _ (hv t)];exact (hMa t N le_rfl).symm
  have hFinish (t:unitInterval):J (t,1)=M.H (m t) (logRay d hd (Ψ a) ζ):=by
    dsimp [J];rw [A.finish _ (hv t),hRayA t]
  have hAvoid (s t:unitInterval):J (s,t)∉M.H (m s) '' criticalPrefixSet d (Ψ a) N:=by
    rw [hE];exact A.avoid _ (hv s) t
  have key:=hTr M (criticalPrefixSet d (Ψ a) N) (criticalPrefixSet_finite _ _ _) (criticalPrefixSet_nonempty _ _ hN)
    m hmC hm0 (fun t=>mem_ball_zero_iff.1 (hmD t)) (hmN 1) J hJC _ _ hStart hFinish hAvoid ℓ hℓ
  rw [hE 1,hv1] at key
  have J0:(fun t:unitInterval=>J (0,t))=F a:=by funext t;dsimp [J];rw [hv0]
  have J1:(fun t:unitInterval=>J (1,t))=F b:=by funext t;dsimp [J];rw [hv1]
  simpa [NearRootArm.shortAt,J0,J1] using key

end GeneralMultibrot.ActualMotionQuasisymmetry
