/- Actual initial step from center, retaining the branching
critical-value labels. The motion is the true restricted labelled
motion of the old and new physical cycles, not a formal Step axiom. -/
module
public import GeneralMultibrot.UnboundedMovingStepData
public import GeneralMultibrot.UnboundedMovingInitialAvoid
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedMovingInitialAvoid GeneralMultibrot.UnboundedMovingStepData
open GeneralMultibrot.UnboundedMovingActualStep GeneralMultibrot.UnboundedMovingActualConf
open GeneralMultibrot.UnboundedMotionLiftCompare GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.Slod
namespace GeneralMultibrot.UnboundedMovingInitialStep
set_option maxHeartbeats 1500000

lemma radius_maps {r:ℝ}(h0:0<r)(h1:r≤1):
    MapsTo (fun t:ℂ=>(r:ℂ)*t) (ball 0 1) (ball 0 1):=by
  intro t ht
  rw [mem_ball_zero_iff] at ht ⊢
  rw [norm_mul,norm_real,Real.norm_of_nonneg h0.le]
  exact (mul_lt_mul_of_pos_left ht h0).trans_le (by simpa using h1)

def restrictMotion (M:Motion)(r:ℝ)(h0:0<r)(h1:r≤1):Motion where
  H:=fun t=>M.H ((r:ℂ)*t)
  start:=fun z=>by simp [M.start]
  hol:=fun z=>(M.hol z).comp (by fun_prop) (radius_maps h0 h1)
  cont:=by
    exact M.cont.comp (by fun_prop : ContinuousOn (fun p : ℂ × ℂ =>((r:ℂ)*p.1,p.2)) _)
      (fun p hp=>⟨radius_maps h0 h1 hp.1,hp.2⟩)
  cont_symm:=by
    exact M.cont_symm.comp (by fun_prop : ContinuousOn (fun p : ℂ × ℂ =>((r:ℂ)*p.1,p.2)) _)
      (fun p hp=>⟨radius_maps h0 h1 hp.1,hp.2⟩)

theorem actual_initial_step:
    ∃ r B:ℝ,0<r∧r≤1/2∧1≤B∧
      ∀ {ι:Type}{d k nm:ℕ}{c:ℂ→ℂ}{w:ι→ℂ→ℂ}{a:ℤ→ℂ→ℂ},
      Track d k nm c w a →
      ∀{W:Finset ℂ},2≤W.card→(W:Set ℂ)=range (fun i=>w i 0)→
      (∀l∈Icc 1 (k*nm),criticalOrbit d (c 0) l∈(W:Set ℂ))→
      (∀t∈ball (0:ℂ) 1,t≠0→∀l∈Icc 1 (k*nm),∀i,criticalOrbit d (c t) l≠w i t)→
      ∀{s:ℂ},‖s‖≤1/2→∀{P Q:ℤ→ℂ→ℂ}{δ:ℝ},0<δ→
      Conf d k nm (c 0) (W:Set ℂ) (fun i=>a i 0) P (B*δ) →
      (∀i,InjOn (P i) (ball 0 (1-δ)))→
      (∀i,Based (range fun j=>w j ((r:ℂ)*s))ᶜ (a i ((r:ℂ)*s)) (Q i))→
      (∀i,Q (i+nm)=Q i)→
      ∃M:Motion,Step d k nm (fun t=>c ((r:ℂ)*t))
        (fun i t=>w i ((r:ℂ)*t)) (fun i t=>a i ((r:ℂ)*t)) W s P Q (B*δ) M:=by
  obtain ⟨r,B,hr,hr1,hB,hAvoid⟩:=actual_initial_avoid
  refine ⟨r,B,hr,hr1,hB,?_⟩
  intro ι d k nm c w a T W hCard hW hz₀ hz s hs P Q δ hδ hCf hInj hBased hPer
  obtain ⟨M,hw,ha⟩:=actual_marked_track_motion T
  have hR:r≤1:=by linarith
  let M':=restrictMotion M r hr hR
  have hRt:∀t∈ball (0:ℂ) 1,‖(r:ℂ)*t‖<r:=by
    intro t ht
    rw [norm_mul,norm_real,Real.norm_of_nonneg hr.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 ht) hr).trans_eq (mul_one _)
  have hsD:s∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 (by linarith)
  have hIm:M'.H s '' (W:Set ℂ)=range fun i=>w i ((r:ℂ)*s):=by
    rw [hW]
    ext z
    constructor
    · rintro ⟨x,⟨i,rfl⟩,rfl⟩
      exact ⟨i,(hw i _ (radius_maps hr hR hsD)).symm⟩
    · rintro ⟨i,rfl⟩
      exact ⟨w i 0,⟨i,rfl⟩,hw i _ (radius_maps hr hR hsD)⟩
  refine ⟨M',⟨T.hd,hs,T.cD.comp (by fun_prop) (radius_maps hr hR),
    fun i=>(T.wD i).comp (by fun_prop) (radius_maps hr hR),
    fun i=>(T.aD i).comp (by fun_prop) (radius_maps hr hR),?_ ,
    fun t ht=>T.wP _ (radius_maps hr hR ht),
    fun t ht=>T.aP _ (radius_maps hr hR ht),?_ ,?_ ,?_ ,?_ ,
    fun i=>hIm.symm ▸ hBased i,hPer,?_⟩⟩
  · intro i j t ht he
    have h:=T.wI i j _ (radius_maps hr hR ht) he
    rw [h];exact fun _ _ => rfl
  · simpa using hW
  · intro i t ht
    simp only [mul_zero]
    exact hw i _ (radius_maps hr hR ht)
  · intro i t ht
    simp only [mul_zero]
    exact ha i _ (radius_maps hr hR ht)
  · simpa using hCf
  · intro t ht i u hu l hl hln
    change M.H ((r:ℂ)*t) (P i u)≠criticalOrbit d (c ((r:ℂ)*t)) l
    exact hAvoid ι W w M hCard hW T.wD
      (fun i j t ht he=>congrFun (T.wI i j t ht he) 0) hw
      (fun x=>criticalOrbit d (c x) l)
      ((differentiable_criticalOrbit d l).comp_differentiableOn T.cD)
      (hz₀ l ⟨hl,hln⟩) (fun t ht hn=>hz t ht hn l ⟨hl,hln⟩)
      (P i) (a i 0) (hCf.based i) δ hδ (hInj i) _ (hRt t ht) _ hu

end GeneralMultibrot.UnboundedMovingInitialStep
