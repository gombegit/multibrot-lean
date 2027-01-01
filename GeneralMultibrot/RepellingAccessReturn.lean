module

public import GeneralMultibrot.RepellingAccessAffine

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.RationalRayLanding

namespace GeneralMultibrot.RepellingAccessibility

set_option maxHeartbeats 1000000

/-- Passage path and marked inverse return force the entire sequence of
affine exterior inverse iterates to agree with the contracting physical
inverse. This removes any assumption of a preselected periodic access. -/
theorem affine_iterate_matches_inverse {d n p : ℕ} (hd : 2≤d)
    {φ χ : ℂ × ℂ → ℂ} (C : GlobalChart d φ χ) {c x : ℂ}
    (hc : c∈multibrotSet d) {g : ℂ→ℂ} {r L : ℝ} (hL : 1<L)
    (hg : ContinuousOn g (closedBall x r))
    (hinv : ∀ z∈closedBall x r,(criticalIter d c)^[n] (g z)=z)
    (hcon : ∀ z∈closedBall x r,‖g z-x‖≤‖z-x‖/L)
    {P : Set ℂ} (hP : IsPreconnected P)
    (hPext : ∀ z∈P,0<z.re) (hPB : ∀ z∈P,Elog χ c z∈closedBall x r)
    {ζ : ℂ} {κ : ℤ} (hζ : ζ∈P)
    (hTζ : affineTurn d (n*p) κ ζ∈P)
    (hEq : Elog χ c (affineTurn d (n*p) κ ζ)=g^[p] (Elog χ c ζ)) :
    ∀ k,∀ z∈P,Elog χ c ((affineTurn d (n*p) κ)^[k] z)
      =g^[p*k] (Elog χ c z) := by
  let T := affineTurn d (n*p) κ
  have hTc : Continuous T := by unfold T affineTurn; fun_prop
  have hTp : ∀ k : ℕ,∀ z : ℂ,0<z.re→0<(T^[k] z).re := by
    intro k
    induction k with
    | zero=>simp
    | succ k ih=>
      intro z hz
      rw [iterate_succ_apply']
      exact affineTurn_positive hd κ (ih z hz)
  have hEc (k : ℕ) : ContinuousOn (fun z=>Elog χ c (T^[k] z)) P :=
    (Elog_continuousOn hd C hc (P:={z : ℂ | 0<z.re}) (fun z hz=>hz)).comp
      (hTc.iterate k).continuousOn (fun z hz=>hTp k z (hPext z hz))
  have hmaps : MapsTo g (closedBall x r) (closedBall x r) := by
    intro z hz
    rw [mem_closedBall_iff_norm]
    exact ((hcon z hz).trans (div_le_self (norm_nonneg _) hL.le)).trans (mem_closedBall_iff_norm.1 hz)
  have hgc (k : ℕ) : ContinuousOn (g^[k]) (closedBall x r) :=
    hg.iterate hmaps k
  intro k
  induction k with
  | zero=>simp
  | succ k ih=>
    apply exterior_lift_eqOn (n:=n*p) hd hc hP
      (f:=fun z=>Elog χ c (T^[k] z)) (hEc (k+1))
      ((hgc (p*(k+1))).comp (Elog_continuousOn hd C hc hPext) hPB)
    · intro z hz
      rw [iterate_succ_apply']
      exact Elog_affineTurn hd C hc (hTp k z (hPext z hz)) κ
    · intro z hz
      change (criticalIter d c)^[n*p] (g^[p*(k+1)] (Elog χ c z))=Elog χ c (T^[k] z)
      rw [ih z hz,show p*(k+1)=p+p*k by ring,iterate_add_apply]
      exact (inverse_iterate_estimate hL hinv hcon
        ((inverse_iterate_estimate hL hinv hcon (hPB z hz) (p*k)).1) p).2.2
    · exact fun z hz=>by rw [Elog_green hd C hc (hTp k z (hPext z hz))]; exact hTp k z (hPext z hz)
    · exact hζ
    · change Elog χ c (T^[k+1] ζ)=g^[p*(k+1)] (Elog χ c ζ)
      rw [iterate_succ_apply,ih (T ζ) hTζ,hEq,
        show p*(k+1)=p*k+p by ring,iterate_add_apply]

/-- Exact affine iterates centered at their unique fixed point. -/
theorem affineTurn_closed_form {d N : ℕ} (hd : 2≤d) (hN : 0<N) (κ : ℤ)
    (ζ : ℂ) (k : ℕ) :
    let v := (κ:ℂ)*(2*Real.pi*I)/((d:ℂ)^N-1)
    (affineTurn d N κ)^[k] ζ=v+(((1:ℝ)/(d:ℝ)^(N*k):ℝ):ℂ)*(ζ-v) := by
  dsimp
  let D : ℂ := (d:ℂ)^N
  let v := (κ:ℂ)*(2*Real.pi*I)/(D-1)
  have hD : 1<(d:ℝ)^N := one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hN.ne'
  have hD0 : D≠0 := by dsimp [D]; exact pow_ne_zero _ (by exact_mod_cast (show d≠0 by omega))
  have hD1 : D-1≠0 := by
    have he : D-1=(((d:ℝ)^N-1:ℝ):ℂ) := by dsimp [D]; push_cast; rfl
    rw [he]
    exact_mod_cast (sub_ne_zero.2 hD.ne')
  have hv : (D-1)*v=(κ:ℂ)*(2*Real.pi*I) := by dsimp [v]; field_simp
  change (affineTurn d N κ)^[k] ζ=v+(((1:ℝ)/(d:ℝ)^(N*k):ℝ):ℂ)*(ζ-v)
  induction k with
  | zero=>simp
  | succ k ih=>
    rw [iterate_succ_apply',ih]
    have hpow : (((1:ℝ)/(d:ℝ)^(N*(k+1)):ℝ):ℂ)
        = ((1:ℝ)/(d:ℝ)^(N*k):ℝ)/D := by
      rw [Nat.mul_succ,pow_add]
      push_cast
      dsimp [D]
      field_simp
    rw [hpow]
    unfold affineTurn
    change (v+(((1:ℝ)/(d:ℝ)^(N*k):ℝ):ℂ)*(ζ-v)+(κ:ℂ)*(2*Real.pi*I))/D=_
    rw [← hv]
    field_simp
    ring

end GeneralMultibrot.RepellingAccessibility
