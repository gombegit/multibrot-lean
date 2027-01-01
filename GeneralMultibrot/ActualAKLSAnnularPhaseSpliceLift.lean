/- Genuine finite annular phase splicing. On the round normalization
of a finite nested physical contour system, each true phase germ
can be matched on its compact trace, while all surrounding literal
analytic collar parameters remain unchanged. -/
module
public import GeneralMultibrot.ActualAKLSFiniteDisjointLogQC

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualAKLSFiniteDisjointLogQC
namespace GeneralMultibrot.ActualAKLSAnnularPhaseSpliceLift
set_option maxHeartbeats 5000000

def roundBand (r R:ℝ):Set ℂ:={z:ℂ|r<‖z‖∧‖z‖<R}

/-- Actual disjoint annular sewing with exact global logarithmic
normalization. The supplied locally calibrated analytic fragments
are retained *as maps and logarithmic lifts*, and the same one lift
equals the identity on every physical collar of the nested family. -/
theorem actual_round_phase_splice_lift (m:ℕ) (r:ℕ→ℝ)
    (hR:∀i≤m,0<r i)(hDec:∀i j,i<j→ j≤m→ r j<r i)
    (K:Fin m→Set ℂ)(H L:Fin m→ℂ→ℂ)
    (hKband:∀i,K i⊆roundBand (r (i.val+1)) (r i.val))
    (D DL:Fin m→ℂ→ℂ)(β:Fin m→NoWanderingDomains.BeltramiCoeff)
    (hD:∀i,NoWanderingDomains.IsQCAnalytic (D i) (β i))
    (hDL:∀i,Continuous (DL i))(hDLE:∀i z,exp (DL i z)=D i (exp z))
    (hDU:∀i,∃U:Set ℂ,IsOpen U∧K i⊆U∧EqOn (D i) (H i) U∧
      ∀z:ℂ,exp z∈U→DL i z=L i z)
    (hSupp:∀i,∃l R:ℝ,r (i.val+1)<l∧R<r i.val∧
      (∀z:ℂ,‖z‖≤l∨R≤‖z‖→D i z=z)∧
      ∀z:ℂ,‖exp z‖≤l∨R≤‖exp z‖→DL i z=z):
    ∃G M:ℂ→ℂ,∃bG:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic G bG∧Continuous M∧
      (∀z,exp (M z)=G (exp z))∧
      (∀i,EqOn G (D i) (roundBand (r (i.val+1)) (r i.val)))∧
      (∀i,∀z:ℂ,exp z∈roundBand (r (i.val+1)) (r i.val)→M z=DL i z)∧
      (∀i,∃V:Set ℂ,IsOpen V∧K i⊆V∧EqOn G (H i) V∧
        ∀z:ℂ,exp z∈V→M z=L i z)∧
      (∀j≤m,∃O:Set ℂ,IsOpen O∧sphere (0:ℂ) (r j)⊆O∧EqOn G id O∧
        ∀z:ℂ,exp z∈O→M z=z)∧
      (∀j≤m,G '' ball (0:ℂ) (r j)=ball 0 (r j))∧G 0=0:=by
  classical
  let V(i:Fin m):Set ℂ:=roundBand (r (i.val+1)) (r i.val)
  have hDis(i j:Fin m)(hij:i≠j):Disjoint (V i) (V j):=by
    apply Set.disjoint_left.2
    intro z hzi hzj
    have hn:i.val≠j.val:=fun h=>hij (Fin.ext h)
    rcases lt_or_gt_of_ne hn with h|h
    · have hRji:r j.val≤r (i.val+1):=by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h|h
        · exact le_of_eq (congrArg r h.symm)
        · exact (hDec _ _ h j.isLt.le).le
      exact (not_lt_of_ge (hzj.2.le.trans hRji)) hzi.1
    · have hRij:r i.val≤r (j.val+1):=by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h|h
        · exact le_of_eq (congrArg r h.symm)
        · exact (hDec _ _ h i.isLt.le).le
      exact (not_lt_of_ge (hzi.2.le.trans hRij)) hzj.1
  have hOut(i:Fin m)(z:ℂ)(hz:z∉V i):D i z=z:=by
    obtain ⟨l,R,hl,hR,hs,_⟩:=hSupp i
    by_cases h:‖z‖≤r (i.val+1)
    · exact hs z (Or.inl (h.trans hl.le))
    · have h':r i.val≤‖z‖:=by
        by_contra! hn
        exact hz ⟨lt_of_not_ge h,hn⟩
      exact hs z (Or.inr (hR.le.trans h'))
  have hLOut(i:Fin m)(z:ℂ)(hz:exp z∉V i):DL i z=z:=by
    obtain ⟨l,R,hl,hR,_,hs⟩:=hSupp i
    by_cases h:‖exp z‖≤r (i.val+1)
    · exact hs z (Or.inl (h.trans hl.le))
    · have h':r i.val≤‖exp z‖:=by
        by_contra! hn
        exact hz ⟨lt_of_not_ge h,hn⟩
      exact hs z (Or.inr (hR.le.trans h'))
  obtain ⟨G,M,bG,hG,hM,hME,hGD,hML,hGOut,hMOut⟩:=
    actual_finite_disjoint_log_QC_combination V hDis D DL β hD hDL hDLE hOut hLOut
  have hVopen(i:Fin m):IsOpen (V i):=(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hG0:G 0=0:=hGOut 0 (by
    intro h
    obtain ⟨i,hi⟩:=mem_iUnion.1 h
    have hn:=hi.1
    rw [norm_zero] at hn
    exact (not_lt_of_ge (hR _ (Nat.succ_le_of_lt i.isLt)).le) hn)
  have hCollar(j:ℕ)(hj:j≤m):∃O:Set ℂ,IsOpen O∧sphere (0:ℂ) (r j)⊆O∧EqOn G id O∧∀z:ℂ,exp z∈O→M z=z:=by
    choose l R hl hRR hs hLS using hSupp
    let O:=⋂i:Fin m,{z:ℂ|‖z‖<l i∨R i<‖z‖}
    have hOo:IsOpen O:=isOpen_iInter_of_finite fun i=>(isOpen_lt continuous_norm continuous_const).union
      (isOpen_lt continuous_const continuous_norm)
    refine ⟨O,hOo,?_,?_,?_⟩
    · intro z hz
      apply mem_iInter.2
      intro i
      change ‖z‖<l i∨R i<‖z‖
      rw [mem_sphere_zero_iff_norm.1 hz]
      by_cases hji : j ≤ i.val
      · right
        rcases eq_or_lt_of_le hji with he|he
        · rw [he];exact hRR i
        · exact (hRR i).trans (hDec _ _ he i.isLt.le)
      · left
        have hij:i.val+1≤j:=by omega
        rcases eq_or_lt_of_le hij with he|he
        · rw [←he];exact hl i
        · exact (hDec _ _ he hj).trans (hl i)
    · intro z hz
      by_cases h:z∈⋃i,V i
      · obtain ⟨i,hi⟩:=mem_iUnion.1 h
        obtain hL|hR:=mem_iInter.1 hz i
        · exact (hGD i hi).trans (hs i z (Or.inl hL.le))
        · exact (hGD i hi).trans (hs i z (Or.inr hR.le))
      · exact hGOut z h
    · intro z hz
      by_cases h:exp z∈⋃i,V i
      · obtain ⟨i,hi⟩:=mem_iUnion.1 h
        obtain hL|hR:=mem_iInter.1 hz i
        · exact (hML i z hi).trans (hLS i z (Or.inl hL.le))
        · exact (hML i z hi).trans (hLS i z (Or.inr hR.le))
      · exact hMOut z h
  have hMaps(j:ℕ)(hj:j≤m):G '' ball (0:ℂ) (r j)=ball 0 (r j):=by
    let E:=hG.1.1.homeomorph G
    have hS:∀z∈sphere (0:ℂ) (r j),G z=z:=by
      intro z hz
      obtain ⟨O,_,hO,hEq,_⟩:=hCollar j hj
      exact hEq (hO hz)
    have hB:G '' sphere (0:ℂ) (r j)=sphere 0 (r j):=by
      ext z
      exact ⟨by rintro ⟨w,hw,rfl⟩;rwa [hS w hw],fun hz=>⟨z,hz,hS z hz⟩⟩
    have hMap(Ω:ℂ≃ₜℂ)(hΩ0:Ω 0=0)(hΩ:SurjOn Ω (sphere (0:ℂ) (r j)) (sphere 0 (r j))):
        MapsTo Ω (ball (0:ℂ) (r j)) (ball 0 (r j)):=by
      intro z hz
      rw [mem_ball_zero_iff] at hz ⊢
      by_contra! h
      let f:ℝ→ℝ:=fun t=>‖Ω ((t:ℂ)*z)‖
      have hf:Continuous f:=continuous_norm.comp (Ω.continuous.comp (by fun_prop))
      have hf0:f 0=0:=by simp [f,hΩ0]
      have hf1:f 1=‖Ω z‖:=by simp [f]
      obtain ⟨t,ht,he⟩:=intermediate_value_Icc zero_le_one hf.continuousOn
        (show r j∈Icc (f 0) (f 1) by rw [hf0,hf1];exact ⟨(hR _ hj).le,h⟩)
      obtain ⟨w,hw,he'⟩:=hΩ (mem_sphere_zero_iff_norm.2 he)
      have hId: w=(t:ℂ)*z:=Ω.injective he'
      have hn:=mem_sphere_zero_iff_norm.1 hw
      rw [hId,norm_mul,norm_real,Real.norm_of_nonneg ht.1] at hn
      have heq: t*‖z‖<r j:=(mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hz
      linarith
    have hMe:=hMap E hG0 (fun z hz=>⟨z,hz,hS z hz⟩)
    have hEi0:E.symm 0=0:=by apply E.injective;rw [E.apply_symm_apply];exact hG0.symm
    have hSi:SurjOn E.symm (sphere (0:ℂ) (r j)) (sphere 0 (r j)):=fun z hz=>⟨z,hz,by
      apply E.injective
      rw [E.apply_symm_apply];exact (hS z hz).symm⟩
    have hMi:=hMap E.symm hEi0 hSi
    ext z
    exact ⟨by rintro ⟨w,hw,rfl⟩;exact hMe hw,fun hz=>⟨E.symm z,hMi hz,E.apply_symm_apply _⟩⟩
  refine ⟨G,M,bG,hG,hM,hME,hGD,hML,?_,hCollar,hMaps,hG0⟩
  intro i
  obtain ⟨U,hU,hKU,hEq,hLEq⟩:=hDU i
  exact ⟨U∩V i,hU.inter (hVopen i),fun z hz=>⟨hKU hz,hKband i hz⟩,
    fun z hz=>(hGD i hz.2).trans (hEq hz.1),
    fun z hz=>(hML i z hz.2).trans (hLEq z hz.1)⟩

end GeneralMultibrot.ActualAKLSAnnularPhaseSpliceLift
