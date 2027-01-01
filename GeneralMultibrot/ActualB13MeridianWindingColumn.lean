/- Signed winding columns of the genuine peripheral accesses.
An arbitrary literal conjugating prefix cancels its own logarithm
increment, while the selected small circle contributes exactly
one at its corresponding puncture and zero at every other mark.
These columns are used only for the abelianization rank argument. -/
module
public import GeneralMultibrot.ActualB13MappedAccessMeridian
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open scoped Real
open GeneralMultibrot.CanonicalWinding GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2000000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1

theorem actual_wind_full_conjugated_loop {a b x:ℂ}{s c:ℝ→ℂ}
    (S:FullPath ({x}ᶜ) a b s)(C:FullPath ({x}ᶜ) b b c):
    wind (join s (join c (reversePath s))) x=wind c x:=by
  obtain ⟨L,hLc,hLe⟩:=exists_log_path S.1 (q:=x) (fun t ht he=>
    (S.2.1 ht) (mem_singleton_iff.2 he))
  obtain ⟨M,hMc,hMe⟩:=exists_log_path C.1 (q:=x) (fun t ht he=>
    (C.2.1 ht) (mem_singleton_iff.2 he))
  let δ:=L 1-M 0
  let N:=fun t=>M t+δ
  have hδ:exp δ=1:=by
    rw[show δ=L 1-M 0 from rfl,exp_sub,hLe 1 oI,hMe 0 zI,S.2.2.2,C.2.2.1]
    exact div_self (by intro he;exact (C.2.1 zI) (mem_singleton_iff.2 (C.2.2.1.trans (sub_eq_zero.1 he))))
  have hN0:N 0=L 1:=by dsimp[N,δ];ring
  have hNe(t:ℝ)(ht:t∈I₁):exp (N t)=c t-x:=by
    rw[show N t=M t+δ from rfl,exp_add,hMe _ ht,hδ,mul_one]
  let Δ:=N 1-L 1
  have hΔ:exp Δ=1:=by
    rw[show Δ=N 1-L 1 from rfl,exp_sub,hNe 1 oI,hLe 1 oI,C.2.2.2,S.2.2.2]
    exact div_self (by intro he;exact (C.2.1 zI) (mem_singleton_iff.2 (C.2.2.1.trans (sub_eq_zero.1 he))))
  let R:ℝ→ℂ:=fun t=>L (1-t)+Δ
  have hRc:ContinuousOn R I₁:=
    (hLc.comp (by fun_prop) (fun t ht=>⟨by linarith[ht.2],by linarith[ht.1]⟩)).add_const Δ
  have hR0:R 0=N 1:=by dsimp[R,Δ];ring_nf
  let P:=join L (join N R)
  have hPc:ContinuousOn P I₁:=join_continuous hLc
    (join_continuous (hMc.add_const δ) hRc hR0.symm)
    (by rw[join_zero,hN0])
  have hP(t:ℝ)(ht:t∈I₁):exp (P t)=join s (join c (reversePath s)) t-x:=by
    simp only[P,GeneralMultibrot.ActualB13LandedPathClass.join]
    by_cases he:t≤1/2
    · simp only[if_pos he]
      exact hLe _ ⟨by linarith[ht.1],by linarith⟩
    · simp only[if_neg he]
      by_cases h':2*t-1≤1/2
      · simp only[if_pos h']
        exact hNe _ ⟨by linarith,by linarith⟩
      · simp only[if_neg h',R,reversePath,exp_add,hΔ,mul_one]
        exact hLe _ ⟨by linarith[ht.2],by linarith⟩
  have hW:=wind_eq hPc hP
  have hQ:=wind_eq hMc hMe
  apply mul_left_cancel₀ two_pi_I_ne_zero
  rw[←hW,←hQ]
  simp only[P,join_zero,join_one,R,sub_self]
  dsimp[Δ,N,δ]
  ring


theorem actual_wind_full_join {a x:ℂ}{s c:ℝ→ℂ}
    (S:FullPath ({x}ᶜ) a a s)(C:FullPath ({x}ᶜ) a a c):
    wind (join s c) x=wind s x+wind c x:=by
  obtain ⟨L,hLc,hLe⟩:=exists_log_path S.1 (q:=x) (fun t ht he=>
    (S.2.1 ht) (mem_singleton_iff.2 he))
  obtain ⟨M,hMc,hMe⟩:=exists_log_path C.1 (q:=x) (fun t ht he=>
    (C.2.1 ht) (mem_singleton_iff.2 he))
  let δ:=L 1-M 0
  let N:=fun t=>M t+δ
  have hδ:exp δ=1:=by
    rw[show δ=L 1-M 0 from rfl,exp_sub,hLe 1 oI,hMe 0 zI,S.2.2.2,C.2.2.1]
    exact div_self (by intro he;exact (C.2.1 zI) (mem_singleton_iff.2 (C.2.2.1.trans (sub_eq_zero.1 he))))
  have hN0:N 0=L 1:=by dsimp[N,δ];ring
  have hNe(t:ℝ)(ht:t∈I₁):exp (N t)=c t-x:=by
    rw[show N t=M t+δ from rfl,exp_add,hMe _ ht,hδ,mul_one]
  let P:=join L N
  have hPc:ContinuousOn P I₁:=join_continuous hLc (hMc.add_const δ) hN0.symm
  have hPe(t:ℝ)(ht:t∈I₁):exp (P t)=join s c t-x:=by
    simp only[P,GeneralMultibrot.ActualB13LandedPathClass.join]
    by_cases he:t≤1/2
    · simp only[if_pos he]
      exact hLe _ ⟨by linarith[ht.1],by linarith⟩
    · simp only[if_neg he]
      exact hNe _ ⟨by linarith,by linarith[ht.2]⟩
  have hW:=wind_eq hPc hPe
  have hS:=wind_eq hLc hLe
  have hC:=wind_eq hMc hMe
  apply mul_left_cancel₀ two_pi_I_ne_zero
  rw[mul_add,←hS,←hC,←hW]
  simp only[P,join_zero,join_one,N,δ]
  ring


/-- Actual winding column for the chosen terminal mark, or for
any distinct omitted point outside the terminal ball. -/
theorem actual_access_meridian_winding_column {O:Set ℂ}{p q x:ℂ}
    {g:ℝ→ℂ}(G:LandedPath O p q g)(hx:x∉O)
    {u ε:ℝ}(hu:0<u)(hu1:u<1)
    (hB:ball q ε\{q}⊆O)(hgu:g u∈ball q ε\{q})
    (hOutside:x=q∨x∉ball q ε):
    wind (accessMeridian q g u) x=if x=q then 1 else 0:=by
  let s:=fun t:ℝ=>g (u*t)
  have hm:MapsTo (fun t:ℝ=>u*t) I₁ I₀:=by
    intro t ht
    exact ⟨mul_nonneg hu.le ht.1,(mul_le_mul_of_nonneg_left ht.2 hu.le).trans_lt (by simpa using hu1)⟩
  have S:FullPath ({x}ᶜ) p (g u) s:=⟨
    G.1.comp (by fun_prop) (fun t ht=>landed_sub (hm ht)),
    fun t ht he=>hx ((mem_singleton_iff.1 he) ▸ G.2.1 (hm ht)),
    by simp[s,G.2.2.1],by simp[s]⟩
  obtain ⟨C,hC⟩:=actual_unit_meridian_path hgu
  have C':FullPath ({x}ᶜ) (g u) (g u) (unitMeridian q (g u)):=
    ⟨C.1,fun t ht he=>hx ((mem_singleton_iff.1 he) ▸ hB (C.2.1 ht)),C.2.2⟩
  have hW:=actual_wind_full_conjugated_loop S C'
  change wind (accessMeridian q g u) x=wind (unitMeridian q (g u)) x at hW
  rw[hW]
  by_cases he:x=q
  · rw[he,if_pos rfl,hC]
  · rw[if_neg he]
    have hNo:x∉ball q ε:=hOutside.resolve_left he
    have P:FullPath (ball q ε) (g u) (g u) (unitMeridian q (g u)):=
      ⟨C.1,C.2.1.mono_right sdiff_subset,C.2.2⟩
    have Q:FullPath (ball q ε) (g u) (g u) (fun _=>g u):=
      ⟨continuousOn_const,fun _ _=>hgu.1,rfl,rfl⟩
    have hClass:Lnd (ball q ε) (unitMeridian q (g u)) (fun _=>g u):=by
      simpa using actual_convex_projection_class (convex_ball q ε) (Φ:=id)
        continuousOn_id (mapsTo_id _) P Q
    have hEnd:unitMeridian q (g u) 1∈ball q ε:=P.2.1 oI
    have hL:=actual_full_lnd_wind_eq hClass hEnd (P.2.2.1.trans P.2.2.2.symm) hNo
    have hGN:g u-x≠0:=sub_ne_zero.2 (fun h=>hNo (h ▸ hgu.1))
    have hConst:wind (fun _=>g u) x=0:=by
      have e:=wind_eq (J:=fun _=>g u) (q:=x) (L:=fun _=>Complex.log (g u-x))
        continuousOn_const (fun _ _=>Complex.exp_log hGN)
      simp only[sub_self] at e
      exact (mul_eq_zero.1 e.symm).resolve_left two_pi_I_ne_zero
    exact hL.trans hConst

end GeneralMultibrot.ActualNormalizedFilledEnd
