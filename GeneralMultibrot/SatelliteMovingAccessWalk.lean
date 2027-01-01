/- SPDX-License-Identifier: Apache-2.0
Extension of Kaarel Kurik, MLC/Centers.lean Inv.pw (Apache-2.0,
pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296) to arbitrary
moving interior initial segments. This permits the genuine root
Koenigs access as the zero-parameter segment instead of a straight
chord whose physical boundary limit would need extra regularity. -/
module
public import GeneralMultibrot.SatelliteMovingRealInverse

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped Real unitInterval
open GeneralMultibrot.SatelliteMovingRealInverse
namespace GeneralMultibrot.SatelliteMovingAccessWalk
noncomputable section
set_option maxHeartbeats 1800000

variable {P h : ℝ→ℂ→ℂ} {v u : ℂ} {M r δ : ℝ} {B : ℝ→ℝ→ℂ}

/-- The actual initial segment lies inside the inverse disk in the
open upper half-plane and connects its base point to its inverse. -/
structure Segment (h : ℝ→ℂ→ℂ) (v u : ℂ) (r δ : ℝ) (B : ℝ→ℝ→ℂ) : Prop where
  cont : ContinuousOn (fun q : ℝ × ℝ => B q.1 q.2) (Ioo (-δ) δ×ˢ Icc 0 1)
  source : ∀ s∈Ioo (-δ) δ,B s 0=u
  target : ∀ s∈Ioo (-δ) δ,B s 1=h s u
  mem : ∀ s∈Ioo (-δ) δ,∀ t∈Icc (0:ℝ) 1,B s t∈closedBall v r
  im_pos : ∀ s∈Ioo (-δ) δ,∀ t∈Icc (0:ℝ) 1,0<(B s t).im

/-- Shrink the parameter interval without changing the inverse disk. -/
def restrict_inv (W : Inv P h v M r δ) {δ' : ℝ} (hδ' : 0<δ') (hle : δ'≤δ) : Inv P h v M r δ' :=
  ⟨W.r_pos,hδ',W.M_gt,W.P_cont.mono (prod_mono (Ioo_subset_Ioo (by linarith) hle) subset_rfl),
    fun s hs => W.lin s (Ioo_subset_Ioo (by linarith) hle hs),
    fun s hs => W.maps s (Ioo_subset_Ioo (by linarith) hle hs),
    fun s hs => W.inv s (Ioo_subset_Ioo (by linarith) hle hs)⟩

/-- Iterate the actual initial segment over each successive unit
parameter-time interval. -/
def walk (h : ℝ→ℂ→ℂ) (B : ℝ→ℝ→ℂ) (s τ : ℝ) : ℂ := (h s)^[⌊τ⌋₊] (B s (τ-⌊τ⌋₊))

theorem walk_eq (S : Segment h v u r δ B) {s : ℝ} (hs : s∈Ioo (-δ) δ)
    (j : ℕ) {τ : ℝ} (hτ : τ∈Icc (j:ℝ) (j+1)) :
    walk h B s τ=(h s)^[j] (B s (τ-j)) := by
  rcases hτ.2.eq_or_lt with e|he
  · have hh : ⌊τ⌋₊=j+1 := by rw [e];exact_mod_cast Nat.floor_natCast (j+1)
    rw [walk,hh,e,Function.iterate_succ_apply]
    congr 1
    rw [show ((j:ℝ)+1)-((j+1:ℕ):ℝ)=0 by push_cast;ring,show (j:ℝ)+1-j=1 by ring,S.source _ hs,S.target _ hs]
  · have hh : ⌊τ⌋₊=j := by rw [Nat.floor_eq_iff ((Nat.cast_nonneg j).trans hτ.1)];exact ⟨hτ.1,he⟩
    rw [walk,hh]

theorem walk_mem (W : Inv P h v M r δ) (S : Segment h v u r δ B) {s τ : ℝ}
    (hs : s∈Ioo (-δ) δ) (hτ : 0≤τ) : walk h B s τ∈closedBall v r := by
  rw [walk_eq S hs _ (Inv.floor_mem hτ)]
  exact W.iter_mem hs (S.mem _ hs _ (Inv.sub_mem' (Inv.floor_mem hτ))) _

theorem walk_im (W : Inv P h v M r δ) (S : Segment h v u r δ B) (hv : v.im=0)
    (hReal : ∀ s∈Ioo (-δ) δ,∀ x : ℂ,x.im=0→(P s x).im=0) {s τ : ℝ}
    (hs : s∈Ioo (-δ) δ) (hτ : 0≤τ) : 0<(walk h B s τ).im := by
  rw [walk_eq S hs _ (Inv.floor_mem hτ)]
  exact W.iter_im hv hReal hs (S.mem _ hs _ (Inv.sub_mem' (Inv.floor_mem hτ))) (S.im_pos _ hs _ (Inv.sub_mem' (Inv.floor_mem hτ))) _

theorem walk_step (W : Inv P h v M r δ) (S : Segment h v u r δ B) {s τ : ℝ}
    (hs : s∈Ioo (-δ) δ) (hτ : 0≤τ) : P s (walk h B s (τ+1))=walk h B s τ := by
  have h1 := Inv.floor_mem hτ
  have h2 : τ+1∈Icc (((⌊τ⌋₊+1:ℕ)):ℝ) ((⌊τ⌋₊+1:ℕ)+1) := by push_cast;exact ⟨by linarith [h1.1],by linarith [h1.2]⟩
  rw [walk_eq S hs _ h1,walk_eq S hs _ h2,Function.iterate_succ_apply',show τ+1-((⌊τ⌋₊+1:ℕ):ℝ)=τ-⌊τ⌋₊ by push_cast;ring]
  exact W.inv s hs _ (W.iter_mem hs (S.mem _ hs _ (Inv.sub_mem' h1)) _)

theorem walk_lim (W : Inv P h v M r δ) (S : Segment h v u r δ B) {ε : ℝ} (hε : 0<ε) :
    ∃ T : ℝ,0≤T∧∀ s∈Ioo (-δ) δ,∀ z∈closedBall v r,h s z=z→∀ τ,T≤τ→‖walk h B s τ-z‖<ε := by
  have h1 : Tendsto (fun j:ℕ => (2/(M+1))^j*(2*r)) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one W.lam_lt.1.le W.lam_lt.2).mul_const (2*r);rwa [zero_mul] at h
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds hε))
  refine ⟨J,Nat.cast_nonneg J,fun s hs z hz hf τ hτ => ?_⟩
  have hτ0 : 0≤τ := (Nat.cast_nonneg J).trans hτ
  rw [walk_eq S hs _ (Inv.floor_mem hτ0)]
  exact (W.iter_contr hs (S.mem _ hs _ (Inv.sub_mem' (Inv.floor_mem hτ0))) hz hf _).trans_lt (hJ _ (Nat.le_floor hτ))

theorem walk_cont (W : Inv P h v M r δ) (S : Segment h v u r δ B) :
    ContinuousOn (fun q : ℝ × ℝ => walk h B q.1 q.2) (Ioo (-δ) δ×ˢ Ici 0) := by
  have h2 : ∀ j : ℕ,ContinuousOn (fun q : ℝ × ℝ => walk h B q.1 q.2) (Ioo (-δ) δ×ˢ Icc (j:ℝ) (j+1)) := fun j => by
    have h3 : ContinuousOn (fun q : ℝ × ℝ => (h q.1)^[j] (B q.1 (q.2-j))) (Ioo (-δ) δ×ˢ Icc (j:ℝ) (j+1)) := by
      refine ContinuousOn.comp (g:=fun q:ℝ × ℂ => (h q.1)^[j] q.2) (f:=fun q:ℝ × ℝ => (q.1,B q.1 (q.2-j))) (W.iter_cont j) ?_
        fun q hq => ⟨hq.1,S.mem _ hq.1 _ (Inv.sub_mem' hq.2)⟩
      refine continuousOn_fst.prodMk ?_
      exact ContinuousOn.comp (g:=fun q:ℝ × ℝ => B q.1 q.2) (f:=fun q:ℝ × ℝ => (q.1,q.2-j)) S.cont (by fun_prop) fun q hq => ⟨hq.1,Inv.sub_mem' hq.2⟩
    exact h3.congr fun q hq => walk_eq S hq.1 j hq.2
  have h3 : ∀ j : ℕ,ContinuousOn (fun q : ℝ × ℝ => walk h B q.1 q.2) (Ioo (-δ) δ×ˢ Icc 0 (j+1:ℝ)) := fun j => by
    induction j with
    | zero => simpa using h2 0
    | succ j ih => 
      have e : Ioo (-δ) δ×ˢ Icc 0 (((j+1:ℕ):ℝ)+1)=Ioo (-δ) δ×ˢ Icc 0 (j+1:ℝ)∪Ioo (-δ) δ×ˢ Icc ((j+1:ℕ):ℝ) ((j+1:ℕ)+1) := by
        rw [←prod_union];congr 1;push_cast
        exact (Icc_union_Icc_eq_Icc (by positivity) (by linarith)).symm
      rw [e]
      intro q hq
      have hcl : ∀ (a b : ℝ) (q : ℝ × ℝ),q∉Ioo (-δ) δ×ˢ Icc a b→q.1∈Ioo (-δ) δ→ContinuousWithinAt (fun q : ℝ × ℝ => walk h B q.1 q.2) (Ioo (-δ) δ×ˢ Icc a b) q :=
        fun a b q he hq => continuousWithinAt_of_notMem_closure fun hc => he ⟨hq,by rw [closure_prod_eq,isClosed_Icc.closure_eq] at hc;exact hc.2⟩
      have hq1 : q.1∈Ioo (-δ) δ := by rcases hq with h|h <;> exact h.1
      refine ContinuousWithinAt.union ?_ ?_
      · by_cases h4:q∈Ioo (-δ) δ×ˢ Icc 0 (j+1:ℝ)
        · exact ih q h4
        · exact hcl _ _ q h4 hq1
      · by_cases h4:q∈Ioo (-δ) δ×ˢ Icc ((j+1:ℕ):ℝ) ((j+1:ℕ)+1)
        · exact h2 (j+1) q h4
        · exact hcl _ _ q h4 hq1
  intro q hq
  have hq2 : (0:ℝ)≤q.2 := hq.2
  have h4 := (Inv.floor_mem hq2).2
  have h5 : q.2<(⌊q.2⌋₊:ℝ)+1 := Nat.lt_floor_add_one _
  refine (h3 ⌊q.2⌋₊ q ⟨hq.1,hq2,h4⟩).mono_of_mem_nhdsWithin ?_
  have h6 : ∀ᶠ p : ℝ × ℝ in 𝓝 q,p.2<(⌊q.2⌋₊:ℝ)+1 := continuousAt_snd.eventually (gt_mem_nhds h5)
  filter_upwards [mem_nhdsWithin_of_mem_nhds h6,self_mem_nhdsWithin] with p h7 h8
  exact ⟨h8.1,h8.2,h7.le⟩

theorem walk_unif (W : Inv P h v M r δ) (S : Segment h v u r δ B) {z : ℝ→ℂ}
    (hz : ∀ s∈Ioo (-δ) δ,z s∈closedBall v r∧h s (z s)=z s) :
    ∀ s₀∈Ioo (-δ) δ,∀ ε>0,∃ δ'>0,∃ T : ℝ,∀ s∈Ioo (-δ) δ,|s-s₀|<δ'→∀ τ,T≤τ→‖walk h B s τ-z s₀‖<ε := by
  intro s₀ hs₀ ε hε
  obtain ⟨T,hT0,hT⟩ := walk_lim W S (show 0<ε/4 by positivity)
  have h1 : ContinuousWithinAt (fun s => walk h B s T) (Ioo (-δ) δ) s₀ :=
    ContinuousWithinAt.comp (g:=fun q:ℝ × ℝ => walk h B q.1 q.2) (f:=fun s:ℝ => (s,T))
      (walk_cont W S (s₀,T) ⟨hs₀,hT0⟩) (by fun_prop) fun s hs => ⟨hs,hT0⟩
  obtain ⟨δ',hδ',h2⟩ := Metric.continuousWithinAt_iff.1 h1 (ε/4) (by positivity)
  refine ⟨δ',hδ',T,fun s hs hd τ hτ => ?_⟩
  have h3 := hT s hs (z s) (hz s hs).1 (hz s hs).2 τ hτ
  have h4 := hT s hs (z s) (hz s hs).1 (hz s hs).2 T le_rfl
  have h5 := h2 hs hd
  have h6 := hT s₀ hs₀ (z s₀) (hz s₀ hs₀).1 (hz s₀ hs₀).2 T le_rfl
  rw [dist_eq_norm] at h5
  have e : walk h B s τ-z s₀=(walk h B s τ-z s)-(walk h B s T-z s)+(walk h B s T-walk h B s₀ T)+(walk h B s₀ T-z s₀) := by ring
  rw [e]
  have h7 := norm_add_le ((walk h B s τ-z s)-(walk h B s T-z s)+(walk h B s T-walk h B s₀ T)) (walk h B s₀ T-z s₀)
  have h8 := norm_add_le ((walk h B s τ-z s)-(walk h B s T-z s)) (walk h B s T-walk h B s₀ T)
  have h9 := norm_sub_le (walk h B s τ-z s) (walk h B s T-z s)
  linarith

end
end GeneralMultibrot.SatelliteMovingAccessWalk
