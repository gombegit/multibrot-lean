/- Degree-general capture propagation for actual finite-depth pairs
of periodic parameter rays, following pinned Kurik Transport §2.
Every root lift and depth identity is the actual degree-d iterate. -/
module
public import GeneralMultibrot.ActualMovingDepthFamily
public import GeneralMultibrot.ActualOrbitPortraitUnlink
public import GeneralMultibrot.PolynomialCovering
public import GeneralMultibrot.ExteriorCovering
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.ActualMovingDepthFamily GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.ExteriorCovering
namespace GeneralMultibrot.UnboundedActualRayCapture
set_option maxHeartbeats 1800000

structure Captures (F : ℂ→ℂ) (n:ℕ) (α:ℂ) (y:Bool→ℝ→ℂ) (U:Set ℂ) (j:ℕ) (g:ℂ→ℂ):Prop where
  mem:α∈U
  cont:ContinuousOn g U
  maps:MapsTo g U U
  inv:∀ z∈U,F (g z)=z
  fix:g α=α
  contr:∀ z∈U,Tendsto (fun m=>g^[m] z) atTop (𝓝 α)
  arcs:∀ σ,∀s∈Icc ((j*n:ℕ):ℝ) ((j+2)*n:ℕ),y σ s∈U
  eqn:∀ σ,∀s∈Icc ((j*n:ℕ):ℝ) ((j+1)*n:ℕ),g (y σ s)=y σ (s+n)

structure RaysAt (d:ℕ) (c:ℂ) (n:ℕ) (y:Bool→ℝ→ℂ) (D:ℝ):Prop where
  cont:∀σ,ContinuousOn (y σ) (Icc 0 D)
  back:∀σ,∀s:ℝ,0≤s→s+n≤D→(criticalIter d c)^[n] (y σ (s+n))=y σ s
  nocrit:∀σ,∀s∈Icc (0:ℝ) D,y σ s∉criticalValueSet d c n

/-- Actual finite-depth Böttcher profiles: high enough to avoid all
critical values, the continued periodic rays carry exact back-return
and no-crossing identities. This also applies outside M when stated
Green-depth clearance is satisfied. -/
theorem actual_rays_at {d n:ℕ} (hd:2≤d) (c:ℂ) (θ:Bool→ℝ) (D:ℝ)
    (hPer:∀σ,phaseAngle (θ σ)^(d^n)=phaseAngle (θ σ))
    (hHigh:(d:ℝ)^n*greenPotential d c 0<(d:ℝ)^(-D)):
    RaysAt d c n (fun σ s=>dynamicalDepthPoint d hd c (θ σ) s) D:=by
  have hd1:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  have hd0:0<(d:ℝ):=by linarith
  have hHigh':∀s:ℝ,s≤D → greenPotential d c 0<(d:ℝ)^(-s):=by
    intro s hs
    have hp:(1:ℝ)≤(d:ℝ)^n:=one_le_pow₀ hd1.le
    have hG:=greenPotential_nonneg d hd c 0
    exact (le_mul_of_one_le_left hG hp).trans_lt (hHigh.trans_le (Real.rpow_le_rpow_of_exponent_le hd1.le (by linarith)))
  refine ⟨?_,?_,?_⟩
  · intro σ
    have hcont:Continuous (fun s:ℝ=>(c,Complex.exp (stripComplex ((d:ℝ)^(-s),θ σ)))):=by
      exact continuous_const.prodMk (continuous_exp.comp (continuous_stripComplex.comp
        (((Real.continuous_const_rpow hd0.ne').comp continuous_neg).prodMk continuous_const)))
    exact (globalChart d hd).chi_cont.comp hcont.continuousOn (fun s hs=>by
      change Real.exp (greenPotential d c 0)<‖stripExp ((d:ℝ)^(-s),θ σ)‖
      rw [stripExp_norm,Real.exp_lt_exp];exact hHigh' s hs.2)
  · intro σ s hs hsD
    rw [depthPoint_iterate hd (hHigh' _ hsD) n,add_sub_cancel_right]
    have he:phaseAngle ((d:ℝ)^n*θ σ)=phaseAngle (θ σ):=by
      rw [show (d:ℝ)^n=((d^n:ℕ):ℝ) by push_cast;rfl,phaseAngle_pow]
      exact hPer σ
    change physicalStrip hd c ((d:ℝ)^(-s),(d:ℝ)^n*θ σ)=physicalStrip hd c ((d:ℝ)^(-s),θ σ)
    rw [physicalStrip_eq_angle_ray,physicalStrip_eq_angle_ray,he]
  · intro σ s hs
    apply not_mem_criticalValueSet_of_green_gt hd c n
    rw [depthPoint_green hd (hHigh' _ hs.2)]
    exact hHigh.trans_le (Real.rpow_le_rpow_of_exponent_le hd1.le (by linarith [hs.2]))

variable {d n:ℕ} {c:ℂ} {y:Bool→ℝ→ℂ} {D:ℝ} {α:ℂ} {U V:Set ℂ} {g:ℂ→ℂ}

/-- Capture advances one turn using the literal actual inverse lift
uniqueness for z^d+c, not a symbolic two-sheet return. -/
lemma Captures.succ (hd:0<d) (R:RaysAt d c n y D) {j:ℕ}
    (h:Captures (criticalIter d c)^[n] n α y U j g)
    (hD:(((j+3)*n:ℕ):ℝ)≤D):Captures (criticalIter d c)^[n] n α y U (j+1) g:=by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  push_cast at hD
  have key : ∀ σ, ∀ s ∈ Icc (((j + 1) * n : ℕ) : ℝ) ((j + 2) * n : ℕ), g (y σ s) = y σ (s + n) := by
    intro σ
    push_cast
    have hsub : ∀ s ∈ Icc (((j : ℝ) + 1) * n) ((j + 2) * n), s ∈ Icc ((j * n : ℕ) : ℝ) ((j + 2) * n : ℕ) := fun s hs => by
      push_cast; constructor <;> nlinarith [hs.1, hs.2]
    have hc1 : ContinuousOn (fun s => g (y σ s)) (Icc (((j : ℝ) + 1) * n) ((j + 2) * n)) :=
      h.cont.comp ((R.cont σ).mono fun s hs => ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩) fun s hs => h.arcs σ s (hsub s hs)
    have hc2 : ContinuousOn (fun s => y σ (s + n)) (Icc (((j : ℝ) + 1) * n) ((j + 2) * n)) :=
      (R.cont σ).comp (continuousOn_id.add continuousOn_const) fun s hs => ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    refine moving_iterate_roots_eqOn hd n (c := fun _ => c) isPreconnected_Icc continuousOn_const hc1 hc2
      (g:=fun s=>y σ s) (fun s hs=>h.inv _ (h.arcs σ s (hsub s hs)))
      (fun s hs=>R.back σ s (by nlinarith [hs.1]) (by nlinarith [hs.2]))
      (fun s hs=>R.nocrit σ s ⟨by nlinarith [hs.1],by nlinarith [hs.2]⟩)
      (y := ((j : ℝ) + 1) * n) ⟨le_rfl, by nlinarith⟩ ?_
    exact h.eqn σ _ (by push_cast; constructor <;> nlinarith)
  refine ⟨h.mem,h.cont,h.maps,h.inv,h.fix,h.contr,fun σ s hs=>?_,key⟩
  push_cast at hs
  by_cases hs2:s≤((j:ℝ)+2)*n
  · exact h.arcs σ s (by push_cast;constructor <;> nlinarith [hs.1])
  · have he:=key σ (s-n) (by push_cast;constructor <;> nlinarith [hs.2])
    rw [sub_add_cancel] at he
    rw [←he]
    exact h.maps (h.arcs σ _ (by push_cast;constructor <;> nlinarith [hs.2]))

lemma Captures.add (hd:0<d) (R:RaysAt d c n y D) {j:ℕ}
    (h:Captures (criticalIter d c)^[n] n α y U j g):
    ∀ m:ℕ,(((j+m+2)*n:ℕ):ℝ)≤D→Captures (criticalIter d c)^[n] n α y U (j+m) g:=by
  intro m
  induction m with
  | zero=>intro _;exact h
  | succ m ih=>
    intro hD
    have hn:(0:ℝ)≤n:=Nat.cast_nonneg n
    push_cast at hD
    exact (ih (by push_cast;nlinarith)).succ hd R (by push_cast;nlinarith)

lemma Captures.shift (hd:0<d) (R:RaysAt d c n y D) {j:ℕ}
    (h:Captures (criticalIter d c)^[n] n α y U j g) {N:ℕ}
    (hD:(((N+2)*n:ℕ):ℝ)≤D) (σ:Bool):
    ∀ i:ℕ,j+i≤N→∀s∈Icc ((j*n:ℕ):ℝ) ((j+2)*n:ℕ),y σ (s+i*n)=g^[i] (y σ s):=by
  have hn:(0:ℝ)≤n:=Nat.cast_nonneg n
  intro i
  induction i with
  | zero=>intro _ s _;simp
  | succ i ih=>
    intro hi s hs
    push_cast at hs hD
    rw [iterate_succ_apply',←ih (by omega) s (by push_cast;exact hs)]
    have hjN:((j:ℝ)+i+1)≤N:=by exact_mod_cast hi
    by_cases h2:s≤((j:ℝ)+1)*n
    · have hc:=h.add hd R i (by push_cast;nlinarith)
      rw [hc.eqn σ (s+i*n) (by push_cast;constructor <;> nlinarith [hs.1,hs.2])]
      push_cast;ring_nf
    · have hc:=h.add hd R (i+1) (by push_cast;nlinarith)
      rw [hc.eqn σ (s+i*n) (by push_cast;constructor <;> nlinarith [hs.2])]
      push_cast;ring_nf

lemma Captures.shrink (hd:0<d) (R:RaysAt d c n y D) {j:ℕ}
    (h:Captures (criticalIter d c)^[n] n α y U j g) {N:ℕ}
    (hD:(((N+2)*n:ℕ):ℝ)≤D) {m:ℕ} (hm:j+m≤N)
    (hVU:V⊆U) (hαV:α∈V) (hgV:MapsTo g V V)
    (hUV:∀ z∈U,g^[m] z∈V):Captures (criticalIter d c)^[n] n α y V (j+m) g:=by
  have hn:(0:ℝ)≤n:=Nat.cast_nonneg n
  have hc:=h.add hd R m (by
    have :((j+m+2)*n:ℕ)≤(N+2)*n:=Nat.mul_le_mul_right _ (by omega)
    exact (by exact_mod_cast this : (↑((j+m+2)*n):ℝ)≤↑((N+2)*n)).trans hD)
  refine ⟨hαV,hc.cont.mono hVU,hgV,fun z hz=>hc.inv z (hVU hz),hc.fix,fun z hz=>hc.contr z (hVU hz),
    fun σ s hs=>?_,hc.eqn⟩
  push_cast at hs
  have he:=h.shift hd R hD σ m hm (s-m*n) (by push_cast;constructor <;> nlinarith [hs.1,hs.2])
  rw [sub_add_cancel] at he
  rw [he]
  exact hUV _ (h.arcs σ _ (by push_cast;constructor <;> nlinarith [hs.1,hs.2]))
end GeneralMultibrot.UnboundedActualRayCapture
