/- Recovery reconstruction: every escaping walk is rejected or long,
so the degree-general checked physical walk-loss estimates bound the
entire escaping transverse mass. The result is conditional only on
the actual Base/Cover assembly, which remains to be supplied. -/
module
public import GeneralMultibrot.PrimitiveWalkLossFullD
@[expose] public section
noncomputable section
open Set MeasureTheory ENNReal
open scoped Classical Finset
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.PrimitiveWalkLossFull
namespace GeneralMultibrot.ActualALEscapingWalkBudget
set_option maxHeartbeats 3000000

theorem actual_escaping_walk_budget (τ D:ℕ)(hD:0<D)(T:ℕ→ℕ→ℕ→ℕ)
    {Cerr:ℝ}(hCerr:0≤Cerr){ε:ℝ}(hε:0<ε):
    ∃C:ℝ,0<C∧∀(p:ℕ) [NeZero p],∀K Wout:ℝ,
      0<K→Wout≤K→4*C/ε≤p→4*C/ε≤K→
      ∀B:Base p τ D 1 (2*K) Wout Cerr,∀V:Cover B T,
        (∀ℓ,B.sTgt (B.seg ℓ (B.slen ℓ-1))=none)→B.μ.real univ≤ε*(p:ℝ)*K:=by
  let η:=ε/8
  have hη:0<η:=by dsimp[η];positivity
  have hd:0<(D:ℝ):=by exact_mod_cast hD
  obtain ⟨m,hmη⟩:=exists_nat_ge (32*(D:ℝ)/ε)
  have hm0:0<(m:ℝ):=lt_of_lt_of_le (by positivity) hmη
  have hm:1≤m:=by exact_mod_cast hm0
  obtain ⟨a,_,ha,hAnti,hCut⟩:=GeneralMultibrot.PrimitiveQuantitative.exists_cutoffs hη hd hm0
  let C₀:=∑s∈Finset.Icc 1 m,2*(D:ℝ)*Base.Mn D a s*(Cerr+14)
  let C₁:=C310 D τ T m (a m)
  have hC₀:0≤C₀:=Finset.sum_nonneg fun _ _=>by positivity
  have hC₁:0≤C₁:=by dsimp[C₁,C310];positivity
  let C:=C₀+C₁+1
  have hC:0<C:=by dsimp[C];positivity
  refine ⟨C,hC,?_⟩
  intro p hp K Wout hK hW hpLarge hKLarge B V hEsc
  letI:NeZero p:=hp
  have hNoShort:∀ℓ,ℓ∉B.Rejected m a→ℓ∈B.Reaches m:=by
    intro ℓ hn
    by_contra hReach
    have hS:ℓ∈B.Short m a:=⟨hn,hReach⟩
    let k:=B.slen ℓ-1
    have hk:k<B.slen ℓ:=Nat.sub_lt (B.slen_pos ℓ) Nat.zero_lt_one
    obtain ⟨α,hα,_⟩:=B.allowed_short hAnti hS hk
    obtain ⟨Y,hY,_⟩:=B.proj_tgt _ α hα
    rw[hEsc ℓ] at hY
    cases hY
  have hCover:(univ:Set B.Leaf)⊆B.Rejected m a∪B.Long m a:=by
    intro ℓ _
    by_cases h:ℓ∈B.Rejected m a
    · exact Or.inl h
    · exact Or.inr ⟨h,hNoShort ℓ h⟩
  have hMass:B.μ.real univ≤B.μ.real (B.Rejected m a)+B.μ.real (B.Long m a):=
    (measureReal_mono hCover (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have hr:=B.mass_rejected_le' hm hCerr ha hAnti hCut
  have hl:=V.mass_long_le hm ha hAnti
  have hp0:0≤(p:ℝ):=Nat.cast_nonneg _
  have hW0:0≤Wout:=(Finset.sum_nonneg fun i _=>B.V_nonneg i).trans B.vert
  have hmE:32*(D:ℝ)≤(m:ℝ)*ε:=(div_le_iff₀ hε).1 hmη
  have hL:4*1*(D:ℝ)*((p:ℝ)*(2*K))/(m:ℝ)≤ε*(p:ℝ)*K/4:=by
    apply (div_le_iff₀ hm0).2
    have hMul:=mul_le_mul_of_nonneg_right hmE (mul_nonneg hp0 hK.le)
    nlinarith
  have hpC:4*C≤(p:ℝ)*ε:=(div_le_iff₀ hε).1 hpLarge
  have hkC:4*C≤K*ε:=(div_le_iff₀ hε).1 hKLarge
  have hCp:C*(p:ℝ)≤ε*(p:ℝ)*K/4:=by
    have h:=mul_le_mul_of_nonneg_right hkC hp0
    nlinarith
  have hCk:C*K≤ε*(p:ℝ)*K/4:=by
    have h:=mul_le_mul_of_nonneg_right hpC hK.le
    nlinarith
  have hConst:C₀*((p:ℝ)+Wout)+C₁*p≤ε*(p:ℝ)*K/2:=by
    have h1:C₀*((p:ℝ)+Wout)≤C₀*((p:ℝ)+K):=mul_le_mul_of_nonneg_left (show (p:ℝ)+Wout≤p+K by linarith) hC₀
    have h2:C₀*((p:ℝ)+K)+C₁*p≤C*p+C*K:=by dsimp[C];nlinarith
    linarith
  have hBnd:=hMass.trans (add_le_add hr hl)
  dsimp[η] at hBnd
  change B.μ.real univ≤ε/8*((p:ℝ)*(2*K))+C₀*((p:ℝ)+Wout)+
    (4*1*(D:ℝ)*(p*(2*K))/m+C₁*p) at hBnd
  linarith
end GeneralMultibrot.ActualALEscapingWalkBudget
