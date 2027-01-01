/-  Exact radial deformation of the actual finite punctured
plane to the central closed round-piece core. The maps preserve
the actual open pieDomain as well. This is the missing bridge
from PcEx proper marked plane classes to based piece classes. -/
module
public import GeneralMultibrot.ActualB14PieceQcRoundRelativeMap
public import GeneralMultibrot.ActualB13PhysicalRadialPush
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualNormalizedFilledEnd GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 5500000
local notation "I₁"=>Icc (0:ℝ) 1
variable {ι:Type*}[Fintype ι]{r:ℝ}(P:RoundAtlas ι r)

def pcExPunctured:Set ℂ:=(range fun i:ι=>(P.B i).symm 0)ᶜ
def pcExCore:Set ℂ:={z|‖P.A z‖≤1∧∀i:ι,1≤‖P.B i z‖}

lemma actual_pcEx_piece_subset_punctured (hr:1<r):pieDomain P.A P.B r⊆pcExPunctured P:=by
  intro z hz he
  obtain ⟨i,rfl⟩:=he
  have h:=hz.2 i
  rw[(P.B i).apply_symm_apply,norm_zero] at h
  exact (not_lt_of_ge (one_div_pos.2 (zero_lt_one.trans hr)).le) h

lemma actual_pcEx_core_subset_piece (hr:1<r):pcExCore P⊆pieDomain P.A P.B r:=by
  have hr':1/r<1:=by rw[div_lt_iff₀ (zero_lt_one.trans hr)];simpa
  exact fun z hz=>⟨hz.1.trans_lt hr,fun i=>hr'.trans_le (hz.2 i)⟩

def outerRadialClamp (t:ℝ)(z:ℂ):ℂ:=P.A.symm (((1-t+t/(max 1 ‖P.A z‖):ℝ):ℂ)*P.A z)
def innerRadialClamp (i:ι)(t:ℝ)(z:ℂ):ℂ:=(P.B i).symm (((1+t*(max 1 ‖P.B i z‖⁻¹-1):ℝ):ℂ)*P.B i z)

lemma actual_outer_clamp_continuous:Continuous (fun x:ℝ × ℂ=>outerRadialClamp P x.1 x.2):=by
  unfold outerRadialClamp
  apply P.A.symm.continuous.comp
  apply Continuous.mul
  · apply Complex.continuous_ofReal.comp
    apply Continuous.add (continuous_const.sub continuous_fst)
    exact continuous_fst.div (continuous_const.sup (P.A.continuous.comp continuous_snd).norm)
      (fun x=>(zero_lt_one.trans_le (le_max_left _ _)).ne')
  · exact P.A.continuous.comp continuous_snd

lemma actual_inner_clamp_continuous (i:ι):ContinuousOn (fun x:ℝ × ℂ=>innerRadialClamp P i x.1 x.2)
    (I₁×ˢpcExPunctured P):=by
  have hC:ContinuousOn (fun x:ℝ × ℂ=>P.B i x.2) (I₁×ˢpcExPunctured P):=(P.B i).continuous.comp_continuousOn continuous_snd.continuousOn
  have hne:∀x∈I₁×ˢpcExPunctured P,‖P.B i x.2‖≠0:=by
    intro x hx he
    apply hx.2
    exact ⟨i,(P.B i).injective (((P.B i).apply_symm_apply 0).trans (norm_eq_zero.1 he).symm)⟩
  unfold innerRadialClamp
  apply (P.B i).symm.continuous.comp_continuousOn
  exact (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.add
    (continuousOn_fst.mul ((continuousOn_const.sup (hC.norm.inv₀ hne)).sub continuousOn_const)))).mul hC

lemma outer_clamp_fix(t:ℝ){z:ℂ}(hz:‖P.A z‖≤1):outerRadialClamp P t z=z:=by
  rw[outerRadialClamp,max_eq_left hz,div_one,sub_add_cancel,Complex.ofReal_one,one_mul,P.A.symm_apply_apply]
lemma outer_clamp_norm {t:ℝ}(ht:t∈I₁){z:ℂ}(hz:1<‖P.A z‖):
    ‖P.A (outerRadialClamp P t z)‖=(1-t)*‖P.A z‖+t:=by
  have hp:0<‖P.A z‖:=zero_lt_one.trans hz
  rw[outerRadialClamp,P.A.apply_symm_apply,norm_mul,norm_real,Real.norm_of_nonneg
    (add_nonneg (sub_nonneg.2 ht.2) (div_nonneg ht.1 (zero_le_one.trans (le_max_left _ _))))]
  rw[max_eq_right hz.le]
  field_simp [hp.ne']
lemma inner_clamp_fix(i:ι)(t:ℝ){z:ℂ}(hz:1≤‖P.B i z‖):innerRadialClamp P i t z=z:=by
  rw[innerRadialClamp,max_eq_left (inv_le_one_of_one_le₀ hz),sub_self,mul_zero,add_zero,Complex.ofReal_one,one_mul,(P.B i).symm_apply_apply]
lemma inner_clamp_norm (i:ι){t:ℝ}(ht:t∈I₁){z:ℂ}(hz:0<‖P.B i z‖)(hz':‖P.B i z‖<1):
    ‖P.B i (innerRadialClamp P i t z)‖=(1-t)*‖P.B i z‖+t:=by
  have he:1≤‖P.B i z‖⁻¹:=(one_le_inv₀ hz).2 hz'.le
  rw[innerRadialClamp,(P.B i).apply_symm_apply,norm_mul,norm_real,Real.norm_of_nonneg
    (by rw[max_eq_right he];nlinarith[mul_nonneg ht.1 (sub_nonneg.2 he)])]
  rw[max_eq_right he]
  field_simp [hz.ne']
  ring

lemma outer_clamp_start (z:ℂ):outerRadialClamp P 0 z=z:=by simp[outerRadialClamp]
lemma inner_clamp_start (i:ι)(z:ℂ):innerRadialClamp P i 0 z=z:=by simp[innerRadialClamp]

/-- The outer clamp preserves the open piece and punctured plane,
and fixes every already central point. -/
theorem actual_outer_clamp_maps (hr:1<r){t:ℝ}(ht:t∈I₁){z:ℂ}(hz:z∈pcExPunctured P):
    outerRadialClamp P t z∈pcExPunctured P∧
    (z∈pieDomain P.A P.B r→ outerRadialClamp P t z∈pieDomain P.A P.B r)∧
    (t=1→‖P.A (outerRadialClamp P t z)‖≤1)∧
    (∀i:ι,1≤‖P.B i z‖→1≤‖P.B i (outerRadialClamp P t z)‖):=by
  have hr':1/r<1:=by rw[div_lt_iff₀ (zero_lt_one.trans hr)];simpa
  by_cases h:‖P.A z‖≤1
  · rw[outer_clamp_fix P t h];exact ⟨hz,id,fun _=>h,fun _ h=>h⟩
  · have h':1<‖P.A z‖:=lt_of_not_ge h
    have hn:=outer_clamp_norm P ht h'
    have hlow:1≤‖P.A (outerRadialClamp P t z)‖:=by rw[hn];nlinarith[mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 h'.le)]
    have hB:∀i,r≤‖P.B i (outerRadialClamp P t z)‖:=by
      intro i;by_contra! he
      exact (not_le_of_gt hr') (hlow.trans (P.nest i _ he))
    refine ⟨?_,?_,?_,fun i _=>hr.le.trans (hB i)⟩
    · rintro ⟨i,he⟩
      have h:=hB i;rw[←he,(P.B i).apply_symm_apply,norm_zero] at h;linarith
    · intro hzO
      refine ⟨?_,fun i=>hr'.trans (hr.trans_le (hB i))⟩
      rw[hn]
      have hle:(1-t)*‖P.A z‖+t≤‖P.A z‖:=by nlinarith[mul_nonneg ht.1 (sub_nonneg.2 h'.le)]
      exact hle.trans_lt hzO.1
    · intro he;rw[hn,he,sub_self,zero_mul,zero_add]

/-- An inner clamp changes only its actual hole and cannot move a
point through a sibling or the outer boundary. -/
theorem actual_inner_clamp_maps (hr:1<r)(i:ι){t:ℝ}(ht:t∈I₁){z:ℂ}(hz:z∈pcExPunctured P):
    innerRadialClamp P i t z∈pcExPunctured P∧
    (z∈pieDomain P.A P.B r→innerRadialClamp P i t z∈pieDomain P.A P.B r)∧
    (t=1→1≤‖P.B i (innerRadialClamp P i t z)‖)∧
    (‖P.A z‖≤1→‖P.A (innerRadialClamp P i t z)‖≤1)∧
    (∀j:ι,j≠i→1≤‖P.B j z‖→1≤‖P.B j (innerRadialClamp P i t z)‖):=by
  have hr':1/r<1:=by rw[div_lt_iff₀ (zero_lt_one.trans hr)];simpa
  by_cases h:1≤‖P.B i z‖
  · rw[inner_clamp_fix P i t h]
    exact ⟨hz,id,fun _=>h,id,fun _ _ h=>h⟩
  · have h':‖P.B i z‖<1:=lt_of_not_ge h
    have hp:0<‖P.B i z‖:=norm_pos_iff.2 (fun he=>hz ⟨i,(P.B i).injective ((P.B i).apply_symm_apply 0 |>.trans he.symm)⟩)
    have hn:=inner_clamp_norm P i ht hp h'
    have hB:‖P.B i z‖≤‖P.B i (innerRadialClamp P i t z)‖∧‖P.B i (innerRadialClamp P i t z)‖≤1:=by
      rw[hn]
      constructor <;> nlinarith[mul_nonneg ht.1 (sub_nonneg.2 h'.le),mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 h'.le)]
    have hA:=P.nest i _ (hB.2.trans_lt hr)
    have hSib:∀j,j≠i → r≤‖P.B j (innerRadialClamp P i t z)‖:=fun j hj=>P.sib i j (Ne.symm hj) _ (hB.2.trans_lt hr)
    refine ⟨?_,?_,?_,fun _=>hA.trans hr'.le,fun j hj _=>hr.le.trans (hSib j hj)⟩
    · rintro ⟨j,he⟩
      by_cases hj:j=i
      · subst j;rw[←he,(P.B i).apply_symm_apply,norm_zero] at hB;linarith
      · have h:=hSib j hj;rw[←he,(P.B j).apply_symm_apply,norm_zero] at h;linarith
    · intro hzO
      refine ⟨hA.trans_lt (hr'.trans hr),fun j=>?_⟩
      by_cases hj:j=i
      · subst j;exact (hzO.2 i).trans_le hB.1
      · exact (hr'.trans hr).trans_le (hSib j hj)
    · intro he;rw[hn,he,sub_self,zero_mul,zero_add]

/-- A simultaneous finite radial homotopy, with the actual open
piece invariant and all unit-rim endpoints fixed. -/
theorem actual_pcEx_piece_retraction (hr:1<r):
    ∃H:ℝ × ℂ→ℂ,ContinuousOn H (I₁×ˢpcExPunctured P)∧
      (∀t∈I₁,MapsTo (fun z=>H (t,z)) (pcExPunctured P) (pcExPunctured P))∧
      (∀t∈I₁,MapsTo (fun z=>H (t,z)) (pieDomain P.A P.B r) (pieDomain P.A P.B r))∧
      (∀z∈pcExPunctured P,H (0,z)=z)∧(∀t∈I₁,∀z∈pcExCore P,H (t,z)=z)∧
      MapsTo (fun z=>H (1,z)) (pcExPunctured P) (pcExCore P):=by
  classical
  have hAux (I:Finset ι):∃H:ℝ × ℂ→ℂ,ContinuousOn H (I₁×ˢpcExPunctured P)∧
      (∀t∈I₁,MapsTo (fun z=>H (t,z)) (pcExPunctured P) (pcExPunctured P))∧
      (∀t∈I₁,MapsTo (fun z=>H (t,z)) (pieDomain P.A P.B r) (pieDomain P.A P.B r))∧
      (∀z∈pcExPunctured P,H (0,z)=z)∧(∀t∈I₁,∀z∈pcExCore P,H (t,z)=z)∧
      ∀z∈pcExPunctured P,‖P.A (H (1,z))‖≤1∧∀i∈I,1≤‖P.B i (H (1,z))‖:=by
    induction I using Finset.induction_on with
    | empty=>
      refine ⟨fun st=>outerRadialClamp P st.1 st.2,(actual_outer_clamp_continuous P).continuousOn,?_,?_,?_,?_,?_⟩
      · intro t ht z hz;exact (actual_outer_clamp_maps P hr ht hz).1
      · intro t ht z hz;exact (actual_outer_clamp_maps P hr ht (actual_pcEx_piece_subset_punctured P hr hz)).2.1 hz
      · intro z _;exact outer_clamp_start P z
      · intro t ht z hz;exact outer_clamp_fix P t hz.1
      · intro z hz;exact ⟨(actual_outer_clamp_maps P hr oI hz).2.2.1 rfl,by simp⟩
    | @insert i I hi ih=>
      obtain ⟨H,hH,hHP,hHO,hH0,hHfix,hH1⟩:=ih
      let L:=fun st:ℝ × ℂ=>innerRadialClamp P i st.1 (H st)
      have hLc:ContinuousOn L (I₁×ˢpcExPunctured P):=
        (actual_inner_clamp_continuous P i).comp (continuousOn_fst.prodMk hH)
          (fun st hst=>⟨hst.1,hHP st.1 hst.1 hst.2⟩)
      refine ⟨L,hLc,?_,?_,?_,?_,?_⟩
      · intro t ht z hz;exact (actual_inner_clamp_maps P hr i ht (hHP t ht hz)).1
      · intro t ht z hz
        exact (actual_inner_clamp_maps P hr i ht (hHP t ht (actual_pcEx_piece_subset_punctured P hr hz))).2.1 (hHO t ht hz)
      · intro z hz;dsimp[L];rw[hH0 z hz,inner_clamp_start]
      · intro t ht z hz;dsimp[L];rw[hHfix t ht z hz,inner_clamp_fix P i t (hz.2 i)]
      · intro z hz
        have hM:=actual_inner_clamp_maps P hr i oI (hHP 1 oI hz)
        exact ⟨hM.2.2.2.1 (hH1 z hz).1,fun j hj=>by
          rcases Finset.mem_insert.1 hj with rfl|hj
          · exact hM.2.2.1 rfl
          · exact hM.2.2.2.2 j (fun he=>hi (he ▸ hj)) ((hH1 z hz).2 j hj)⟩
  obtain ⟨H,hH,hHP,hHO,hH0,hHF,hH1⟩:=hAux Finset.univ
  exact ⟨H,hH,hHP,hHO,hH0,hHF,fun z hz=>⟨(hH1 z hz).1,fun i=>(hH1 z hz).2 i (Finset.mem_univ _)⟩⟩

end GeneralMultibrot.ActualB14PieceQc
