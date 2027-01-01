/- Actual finite configuration motion over compact parameter families.
Explicit finite short point moves give the ambient homeomorphisms;
the joint inverse is proper by uniform compact support.  This is
the true higher-degree marking ingredient, not an isotopy axiom.
Reconstructed proof draft; fresh validation pending. -/
module
public import GeneralMultibrot.ActualPrimitiveFinitePointStep
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.UniformSpace.HeineCantor
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric
open scoped Classical
open GeneralMultibrot.ActualPrimitiveFinitePointStep
namespace GeneralMultibrot.ActualPrimitiveFiniteConfigurationMotion
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000

theorem actual_finite_positive_min {ι:Type*}[Fintype ι](a:ι→ℝ)(ha:∀i,0<a i):
    ∃δ:ℝ,0<δ∧∀i,δ≤a i:=by
  classical
  by_cases h:Nonempty ι
  · letI:Nonempty ι:=h
    obtain ⟨i,_,hi⟩:=Finset.exists_min_image Finset.univ a (Finset.univ_nonempty)
    exact ⟨a i,ha i,fun j=>hi j (Finset.mem_univ _)⟩
  · exact ⟨1,one_pos,fun i=>False.elim (h ⟨i⟩)⟩

variable {B:Type*}[MetricSpace B][CompactSpace B][Nonempty B]
variable {n:ℕ}
variable (a:B × unitInterval→Fin n→ℂ)
variable (ha:∀i,Continuous (fun q=>a q i))
variable (hi:∀q,Injective (a q))

include ha hi in
theorem actual_motion_separation:∃r:ℝ,0<r∧∀q i j,i≠j→2*r≤dist (a q i) (a q j):=by
  have hSep:∀z:{ij:Fin n × Fin n//ij.1≠ij.2},∃e>0,∀q, e≤dist (a q z.val.1) (a q z.val.2):=by
    intro z
    have hC:Continuous (fun q:B × unitInterval=>dist (a q z.val.1) (a q z.val.2)):=(ha z.val.1).dist (ha z.val.2)
    obtain ⟨q,hq,hm⟩:=isCompact_univ.exists_isMinOn Set.univ_nonempty hC.continuousOn
    let r:=dist (a q z.val.1) (a q z.val.2)
    have hr:0<r:=dist_pos.mpr (fun he=>z.2 (hi q he))
    exact ⟨r,hr,fun w=>hm (mem_univ w)⟩
  choose e he hE using hSep
  letI:Fintype {ij:Fin n × Fin n//ij.1≠ij.2}:=Fintype.ofFinite _
  obtain ⟨δ,hδ,hLower⟩:=actual_finite_positive_min e he
  refine ⟨δ/2,half_pos hδ,fun q i j hn=>?_⟩
  let z:{ij:Fin n × Fin n//ij.1≠ij.2}:=⟨(i,j),hn⟩
  have h:δ≤dist (a q i) (a q j):=(hLower z).trans (hE z q)
  linarith

def time (N k:ℕ):unitInterval:=⟨min 1 ((k:ℝ)/(N:ℝ)), by positivity,min_le_left _ _⟩
theorem time_eq {N k:ℕ}(hN:0<N)(hk:k≤N):
    ((time N k):ℝ)=(k:ℝ)/(N:ℝ):=min_eq_right ((div_le_one (by exact_mod_cast hN)).2 (by exact_mod_cast hk))
theorem time_zero(N:ℕ):time N 0=0:=Subtype.ext (by simp[time])
theorem time_final {N:ℕ}(hN:0<N):time N N=1:=Subtype.ext (by simp[time,show (N:ℝ)≠0 by exact_mod_cast hN.ne'])

include ha in
theorem actual_motion_uniform_time_step {r:ℝ}(hr:0<r):
    ∃N:ℕ,0<N∧∀b:B,∀k<N,∀i:Fin n,
      dist (a (b,time N (k+1)) i) (a (b,time N k) i)≤r/2:=by
  have hU(i:Fin n):UniformContinuous (fun q=>a q i):=CompactSpace.uniformContinuous_of_continuous (ha i)
  have hδ:∀i:Fin n,∃δ>0,∀q q':B × unitInterval,dist q q'<δ→dist (a q i) (a q' i)<r/2:=
    fun i=>Metric.uniformContinuous_iff.1 (hU i) _ (half_pos hr)
  choose δ hδp hD using hδ
  obtain ⟨ε,hε,hεD⟩:=actual_finite_positive_min δ hδp
  obtain ⟨N,hN⟩:=exists_nat_gt (max 1 (1/ε))
  have hN0:0<N:=by exact_mod_cast (show 0<(N:ℝ) from zero_lt_one.trans_le ((le_max_left _ _).trans hN.le))
  refine ⟨N,hN0,?_⟩
  intro b k hk i
  have hNN:0<(N:ℝ):=by exact_mod_cast hN0
  have hStep:1/(N:ℝ)<ε:=by
    rw[div_lt_iff₀ hNN]
    have H:1/ε<(N:ℝ):=(le_max_right _ _).trans_lt hN
    have H':1<(N:ℝ)*ε:=(div_lt_iff₀ hε).1 H
    simpa[mul_comm] using H'
  apply le_of_lt
  apply hD i
  apply lt_of_lt_of_le _ (hεD i)
  -- The product metric is the literal maximum metric; b is fixed.
  rw[Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
  change dist ((time N (k+1):unitInterval):ℝ) ((time N k:unitInterval):ℝ)<ε
  rw[time_eq hN0 (by omega),time_eq hN0 (by omega)]
  rw[Real.dist_eq,show ((k+1:ℕ):ℝ)/(N:ℝ)-(k:ℝ)/(N:ℝ)=1/(N:ℝ) by push_cast;ring,abs_of_nonneg (by positivity)]
  exact hStep

def composeMoves (r:ℝ) (N:ℕ) (a:B × unitInterval→Fin n→ℂ) (b:B) : ℕ → ℂ → ℂ
  | 0 => id
  | k+1 =>move r n (a (b,time N k)) (a (b,time N (k+1)))∘composeMoves r N a b k

include ha in
theorem composeMoves_cont(r:ℝ)(N k:ℕ):
    Continuous (fun p:B × ℂ=>composeMoves r N a p.1 k p.2):=by
  induction k with
  |zero=>exact continuous_snd
  |succ k ih=>
    let x:B→Fin n→ℂ:=fun b=>a (b,time N k)
    let y:B→Fin n→ℂ:=fun b=>a (b,time N (k+1))
    have hx(i:Fin n):Continuous (fun b=>x b i):=(ha i).comp (continuous_id.prodMk continuous_const)
    have hy(i:Fin n):Continuous (fun b=>y b i):=(ha i).comp (continuous_id.prodMk continuous_const)
    have hM:=move_continuous r n x y hx hy
    exact hM.comp (continuous_fst.prodMk ih)

theorem composeMoves_homeo {r:ℝ}(hr:0<r)(N:ℕ)
    (hStep:∀b:B,∀k<N,∀i:Fin n,dist (a (b,time N (k+1)) i) (a (b,time N k) i)≤r/2):
    ∀k≤N,∀b:B,IsHomeomorph (composeMoves r N a b k):=by
  intro k
  induction k with
  |zero=>intro _ b;exact (Homeomorph.refl ℂ).isHomeomorph
  |succ k ih=>
    intro hk b
    exact (move_homeomorph hr n _ _ (hStep b k (by omega))).comp (ih (by omega) b)

theorem composeMoves_points {r:ℝ}(hr:0<r)(N:ℕ)
    (hStep:∀b:B,∀k<N,∀i:Fin n,dist (a (b,time N (k+1)) i) (a (b,time N k) i)≤r/2)
    (hSep:∀q i j,i≠j→2*r≤dist (a q i) (a q j)):
    ∀k≤N,∀b:B,∀i:Fin n,composeMoves r N a b k (a (b,0) i)=a (b,time N k) i:=by
  intro k
  induction k with
  |zero=>intro _ b i;simp[composeMoves,time_zero]
  |succ k ih=>
    intro hk b i
    change move r n (a (b,time N k)) (a (b,time N (k+1)))
      (composeMoves r N a b k (a (b,0) i))=a (b,time N (k+1)) i
    rw[ih (by omega),move_points hr n _ _ (hStep b k (by omega)) (hSep (b,time N k)) i]

theorem composeMoves_off {r:ℝ}(hr:0<r)(N k:ℕ)(b:B)(z:ℂ)
    (hOff:∀t:unitInterval,∀i:Fin n,r≤dist z (a (b,t) i)):
    composeMoves r N a b k z=z:=by
  induction k with
  |zero=>rfl
  |succ k ih=>
    change move r n (a (b,time N k)) (a (b,time N (k+1))) (composeMoves r N a b k z)=z
    rw[ih,move_off hr n _ _ _ (hOff (time N k))]

end GeneralMultibrot.ActualPrimitiveFiniteConfigurationMotion
