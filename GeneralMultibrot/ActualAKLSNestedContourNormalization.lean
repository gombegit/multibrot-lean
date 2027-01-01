/- Exact simultaneous normalization of finitely many nested genuine
QC-parametrized contours, retaining their literal open collar charts.
No analytic regularity of the moved inner curves is required: compose
their actual QC fillings and localize inside the previously normalized
round disk. The common interior point is fixed by one final disk
fragment. -/
module
public import GeneralMultibrot.ActualAKLSFragmentBundle

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualAKLSAnnularQCFragment
namespace GeneralMultibrot.ActualAKLSNestedContourNormalization
set_option maxHeartbeats 5000000

lemma supported_inverse_identity {E:ℂ≃ₜℂ}{t:ℝ}(h:∀z:ℂ,t≤‖z‖→ E z=z)
    (z:ℂ)(hz:t≤‖z‖):E.symm z=z:=by
  apply E.injective
  rw [E.apply_symm_apply,h z hz]

lemma supported_ball_image {E:ℂ≃ₜℂ}{t R:ℝ}(h:∀z:ℂ,t≤‖z‖→ E z=z)(ht:t≤R):
    E '' ball (0:ℂ) R=ball 0 R:=by
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    by_contra hz'
    have hN:R≤‖E z‖:=le_of_not_gt (fun h=>hz' (mem_ball_zero_iff.2 h))
    have he:E (E z)=E z:=h _ (ht.trans hN)
    have hE:E z=z:=E.injective he
    exact hz' (hE.symm ▸ hz)
  · intro hw
    refine ⟨E.symm w,?_,E.apply_symm_apply _⟩
    by_contra he
    have hN:R≤‖E.symm w‖:=le_of_not_gt (fun h=>he (mem_ball_zero_iff.2 h))
    have hx:E (E.symm w)=E.symm w:=h _ (ht.trans hN)
    rw [E.apply_symm_apply] at hx
    exact he (hx ▸ hw)

lemma inverse_supported_ball_image {E:ℂ≃ₜℂ}{t R:ℝ}(h:∀z:ℂ,t≤‖z‖→ E z=z)(ht:t≤R):
    E.symm '' ball (0:ℂ) R=ball 0 R:=
  supported_ball_image (E:=E.symm) (fun z hz=>supported_inverse_identity h z hz) ht

def exactCollar (G F:ℂ→ℂ)(r:ℝ):Prop:=
  ∃V:Set ℂ,IsOpen V∧sphere (0:ℂ) 1⊆V∧∀z∈V,G (F z)=(r:ℂ)*z

theorem actual_nested_contour_normalization (m:ℕ)(hm:0<m)
    (F:ℕ→ℂ→ℂ)(β:ℕ→ NoWanderingDomains.BeltramiCoeff)
    (hF:∀i<m,NoWanderingDomains.IsQCAnalytic (F i) (β i))
    (r:ℕ→ℝ)(hr:∀i<m,0<r i)
    (hDec:∀i j, i<j→ j<m→ r j<r i)
    (hNest:∀i j,i<j→ j<m→ F j '' closedBall (0:ℂ) 1⊆F i '' ball 0 1)
    (hZero:(0:ℂ)∈F (m-1) '' ball 0 1):
    ∃G:ℂ→ℂ,∃bG:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic G bG∧G 0=0∧
      (∀i<m,G '' (F i '' ball (0:ℂ) 1)=ball 0 (r i))∧
      ∀i<m,exactCollar G (F i) (r i):=by
  have hFin(n:ℕ)(hn:n≤m):
      ∃G:ℂ→ℂ,∃bG:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic G bG∧
      (∀i<n,G '' (F i '' ball (0:ℂ) 1)=ball 0 (r i))∧
      ∀i<n,exactCollar G (F i) (r i):=by
    induction n with
    | zero=>
      obtain ⟨b,hb⟩:=qc_affine (a:=1) one_ne_zero 0
      exact ⟨fun z=>z,b,by simpa only [one_mul,add_zero] using hb,by simp,by simp⟩
    | succ n ih=>
      have hnm:n<m:=by omega
      obtain ⟨G,bG,hG,hImg,hCol⟩:=ih (Nat.le_of_succ_le hn)
      have hRn:0<r n:=hr n hnm
      let A:ℂ→ℂ:=fun z=>(r n:ℂ)⁻¹*z
      obtain ⟨bA',hA'⟩:=qc_affine (a:=(r n:ℂ)⁻¹) (inv_ne_zero (by exact_mod_cast hRn.ne')) 0
      have hA:NoWanderingDomains.IsQCAnalytic A bA':=by simpa [A] using hA'
      obtain ⟨bFA,hFA⟩:=qc_comp (hF n hnm) hA
      obtain ⟨bQ,hQ⟩:=qc_comp hG hFA
      let Q:=G∘F n∘A
      have hAn(z:ℂ):‖A z‖=‖z‖/r n:=by
        dsimp [A]
        rw [norm_mul,norm_inv,norm_real,Real.norm_of_nonneg hRn.le,div_eq_mul_inv,mul_comm]
      have hAQ(z:ℂ):A ((r n:ℂ)*z)=z:=by
        dsimp [A]
        rw [←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hRn.ne'),one_mul]
      have hAimg:A '' closedBall (0:ℂ) (r n)=closedBall 0 1:=by
        ext z
        constructor
        · rintro ⟨w,hw,rfl⟩
          rw [mem_closedBall_zero_iff,hAn,div_le_one hRn]
          exact mem_closedBall_zero_iff.1 hw
        · intro hz
          refine ⟨(r n:ℂ)*z,mem_closedBall_zero_iff.2 ?_,hAQ z⟩
          rw [norm_mul,norm_real,Real.norm_of_nonneg hRn.le]
          simpa using mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hz) hRn.le
      have hAimgB:A '' ball (0:ℂ) (r n)=ball 0 1:=by
        ext z
        constructor
        · rintro ⟨w,hw,rfl⟩
          rw [mem_ball_zero_iff,hAn,div_lt_one hRn]
          exact mem_ball_zero_iff.1 hw
        · intro hz
          refine ⟨(r n:ℂ)*z,mem_ball_zero_iff.2 ?_,hAQ z⟩
          rw [norm_mul,norm_real,Real.norm_of_nonneg hRn.le]
          simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hz) hRn
      have hQimg:Q '' closedBall (0:ℂ) (r n)=G '' (F n '' closedBall 0 1):=by
        simp only [Q,image_comp,hAimg]
      have hQimgB:Q '' ball (0:ℂ) (r n)=G '' (F n '' ball 0 1):=by
        simp only [Q,image_comp,hAimgB]
      have hRad:∃R:ℝ,r n<R∧Q '' closedBall (0:ℂ) (r n)⊆ball 0 R∧∀i<n,R≤r i:=by
        by_cases h:n=0
        · obtain ⟨M,hM⟩:=((isCompact_closedBall (0:ℂ) (r n)).image hQ.1.1.continuous).isBounded.subset_ball (0:ℂ)
          let R:=max M (r n)+1
          exact ⟨R,by dsimp [R];linarith [le_max_right M (r n)],
            hM.trans (ball_subset_ball (by dsimp [R];linarith [le_max_left M (r n)])),fun i hi=>by omega⟩
        · let R:=r (n-1)
          have hPrev:n-1<n:=by omega
          have hPrevM:n-1<m:=hPrev.trans hnm
          have hSmall:r n<R:=hDec _ _ hPrev hnm
          have hQin:Q '' closedBall (0:ℂ) (r n)⊆ball 0 R:=by
            rw [hQimg,←hImg (n-1) hPrev]
            exact image_mono (hNest (n-1) n hPrev hnm)
          exact ⟨R,hSmall,hQin,fun i hi=>by
            rcases eq_or_lt_of_le (Nat.le_pred_of_lt hi) with he|he
            · rw [he]
              exact le_rfl
            · exact (hDec _ _ he hPrevM).le⟩
      obtain ⟨R,hRnR,hQin,hROld⟩:=hRad
      obtain ⟨P,bP,hP,⟨V,hVo,hKV,hPE⟩,t,ht,hOut⟩:=
        actual_disk_QC_fragment_radius hQ (hRn.trans hRnR) (isCompact_closedBall (0:ℂ) (r n))
          ⟨0,mem_closedBall_self hRn.le⟩ (closedBall_subset_ball hRnR) hQin
      let E:=hP.1.1.homeomorph P
      obtain ⟨bI,hI⟩:=hP.inverse_isQCAnalytic
      obtain ⟨bG',hG'⟩:=qc_comp hI hG
      let G':ℂ→ℂ:=E.symm∘G
      have hOut':∀z:ℂ,t≤‖z‖→ E.symm z=z:=supported_inverse_identity (E:=E) hOut
      have hPEB:EqOn P Q (ball (0:ℂ) (r n)):=hPE.mono (ball_subset_closedBall.trans hKV)
      have hImgN:G' '' (F n '' ball (0:ℂ) 1)=ball 0 (r n):=by
        rw [show G'=E.symm∘G from rfl,image_comp,←hQimgB,←hPEB.image_eq]
        ext z
        constructor
        · rintro ⟨_,⟨w,hw,rfl⟩,he⟩
          have hEq:E.symm (E w)=z:=he
          rw [E.symm_apply_apply] at hEq
          exact hEq ▸ hw
        · intro hz
          exact ⟨P z,mem_image_of_mem _ hz,E.symm_apply_apply z⟩
      have hColN:exactCollar G' (F n) (r n):=by
        let W:=(fun z:ℂ=>(r n:ℂ)*z)⁻¹' V
        refine ⟨W,hVo.preimage (by fun_prop),?_,?_⟩
        · intro z hz
          apply hKV
          rw [mem_closedBall_zero_iff,norm_mul,norm_real,Real.norm_of_nonneg hRn.le,mem_sphere_zero_iff_norm.1 hz,mul_one]
        · intro z hz
          change E.symm (G (F n z))=(r n:ℂ)*z
          apply E.injective
          rw [E.apply_symm_apply]
          have hh:=hPE hz
          change E ((r n:ℂ)*z)=G (F n (A ((r n:ℂ)*z))) at hh
          rw [hAQ z] at hh
          exact hh.symm
      refine ⟨G',bG',hG',?_,?_⟩
      · intro i hi
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he|he
        · subst i;exact hImgN
        · rw [show G'=E.symm∘G from rfl,image_comp,hImg i he]
          exact inverse_supported_ball_image (E:=E) hOut (ht.le.trans (hROld i he))
      · intro i hi
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he|he
        · subst i;exact hColN
        · obtain ⟨O,hOo,hO,hEO⟩:=hCol i he
          let W:=O∩{z:ℂ|t<‖(r i:ℂ)*z‖}
          refine ⟨W,hOo.inter (isOpen_lt continuous_const (by fun_prop)),?_,?_⟩
          · intro z hz
            refine ⟨hO hz,?_⟩
            change t<‖(r i:ℂ)*z‖
            rw [norm_mul,norm_real,Real.norm_of_nonneg (hr i (he.trans hnm)).le,
              mem_sphere_zero_iff_norm.1 hz,mul_one]
            exact ht.trans_le (hROld i he)
          · intro z hz
            change E.symm (G (F i z))=(r i:ℂ)*z
            rw [hEO z hz.1,hOut' _ hz.2.le]
  obtain ⟨G,bG,hG,hImg,hCol⟩:=hFin m le_rfl
  let R:=r (m-1)
  have hlast:m-1<m:=by omega
  have hR:0<R:=hr _ hlast
  have hG0:G 0∈ball (0:ℂ) R:=hImg _ hlast ▸ mem_image_of_mem _ hZero
  let A:ℂ→ℂ:=fun z=>z-G 0
  obtain ⟨bA,hA⟩:=qc_affine (a:=1) one_ne_zero (-G 0)
  have hA':NoWanderingDomains.IsQCAnalytic A bA:=by simpa [A,sub_eq_add_neg] using hA
  obtain ⟨P,bP,hP,⟨V,hVo,hV,hPA⟩,t,ht,hOut⟩:=actual_disk_QC_fragment_radius hA' hR
    (isCompact_singleton (x:=G 0)) (singleton_nonempty _) (singleton_subset_iff.2 hG0)
    (by rw [image_singleton,show A (G 0)=0 from sub_self _];exact singleton_subset_iff.2 (mem_ball_self hR))
  obtain ⟨bG',hG'⟩:=qc_comp hP hG
  let E:=hP.1.1.homeomorph P
  let G':ℂ→ℂ:=P∘G
  have hT(i:ℕ)(hi:i<m):t<r i:=by
    rcases eq_or_lt_of_le (Nat.le_pred_of_lt hi) with he|he
    · rwa [he]
    · exact ht.trans (hDec _ _ he hlast)
  refine ⟨G',bG',hG',?_,?_,?_⟩
  · change P (G 0)=0
    rw [hPA (hV (mem_singleton _))]
    exact sub_self _
  · intro i hi
    rw [show G'=P∘G from rfl,image_comp,hImg i hi]
    exact supported_ball_image (E:=E) hOut (hT i hi).le
  · intro i hi
    obtain ⟨O,hOo,hO,hEO⟩:=hCol i hi
    let W:=O∩{z:ℂ|t<‖(r i:ℂ)*z‖}
    refine ⟨W,hOo.inter (isOpen_lt continuous_const (by fun_prop)),?_,?_⟩
    · intro z hz
      refine ⟨hO hz,?_⟩
      change t<‖(r i:ℂ)*z‖
      rw [norm_mul,norm_real,Real.norm_of_nonneg (hr i hi).le,mem_sphere_zero_iff_norm.1 hz,mul_one]
      exact hT i hi
    · intro z hz
      change P (G (F i z))=(r i:ℂ)*z
      rw [hEO z hz.1,hOut _ hz.2.le]

end GeneralMultibrot.ActualAKLSNestedContourNormalization
