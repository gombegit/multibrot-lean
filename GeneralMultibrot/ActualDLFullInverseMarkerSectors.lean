/- Complete marked inverse sectors of a true outside beta-side
attachment. Every integer preimage bin is calibrated by its genuine
global ray at the sample j/d^s, and all vertices are distinct by
actual regular polynomial return injectivity on landed phases. -/
module
public import GeneralMultibrot.ActualDLSectorPullbacks
public import GeneralMultibrot.ActualDLNormalizedThinBush
public import GeneralMultibrot.ActualDLAttachmentSectorMarks
public import GeneralMultibrot.ActualDLOrdinaryGlobalOrder
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualDLSectorPullbacks GeneralMultibrot.ActualDLActualTree
open GeneralMultibrot.ActualDLNormalizedThinBush GeneralMultibrot.ActualDLAttachmentSectorMarks
open GeneralMultibrot.ActualDLOrdinaryGlobalOrder GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualFixedSectorComplements GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualInverseSectorExact
open GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualDLFullInverseMarkerSectors
set_option maxHeartbeats 2300000

/-- At every integer bin the actual full inverse outside sector
exists, with both endpoint lifts normalized by the same integer. -/
theorem actual_complete_inverse_marker_sectors {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {E:Set ℂ}(hEG:E⊆filledJuliaSet d c)(hEM:MapsTo (criticalIter d c) E E)(hcE:c∈E)
    (R:RaySector hd c)(hx:R.x∈E)(hDis:Disjoint E R.reg)
    (hA0:R.A<0)(hB0:0<R.B)(hReg:∀j:ℕ,(criticalIter d c)^[j] c≠R.x)(s:ℕ):
    let K:=((criticalIter d c)^[s])⁻¹'E
    ∃P:Fin (d^s)→RaySector hd c,
      Injective (fun j=>(P j).x)∧
      ∀j,(P j).A=(R.A+j.val)/(d:ℝ)^s∧(P j).B=(R.B+j.val)/(d:ℝ)^s∧
        (criticalIter d c)^[s] (P j).x=R.x∧(P j).x∈K∧Disjoint K (P j).reg∧
        closure (P j).reg∩K={(P j).x}∧physicalStrip hd c (1,j.val/(d:ℝ)^s)∈(P j).reg∧
        BijOn ((criticalIter d c)^[s]) (P j).reg R.reg:=by
  classical
  let f:=criticalIter d c
  let F:=f^[s]
  let K:=F⁻¹'E
  let D:ℝ:=(d:ℝ)^s
  have hD:0<D:=by positivity
  have hKG:K⊆filledJuliaSet d c:=by
    intro z hz
    have he:F z∈filledJuliaSet d c:=hEG hz
    change z∈F⁻¹'filledJuliaSet d c at he
    rwa[iterate_filled_preimage hd c] at he
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,R.A)) (𝓝[>] 0) (𝓝 R.x):=by simp only[physicalStrip_eq_angle_ray];exact R.Al
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,R.B)) (𝓝[>] 0) (𝓝 R.x):=by simp only[physicalStrip_eq_angle_ray];exact R.Bl
  have hCrit:∀m:ℕ,f^[m] c∉R.reg:=fun m h=>disjoint_left.1 hDis ((hEM.iterate m) hcE) h
  have hP(j:Fin (d^s)):∃P:RaySector hd c,
        P.A=(R.A+j.val)/D∧P.B=(R.B+j.val)/D∧F P.x=R.x∧
        physicalStrip hd c (1,j.val/D)∈P.reg∧BijOn F P.reg R.reg:=by
    let z:=physicalStrip hd c (1,j.val/D)
    have hzF:F z∈R.reg:=by
      change f^[s] (physicalStrip hd c (1,j.val/D))∈R.reg
      rw[physicalStrip_iterate hd hc (q:=(1,j.val/D)) one_pos s]
      change physicalStrip hd c (D*1,D*(j.val/D))∈R.reg
      rw[mul_one,mul_div_cancel₀ _ hD.ne']
      apply (exterior_mem_sector_iff hd hc R.AB R.B1 hAL hBL
        (show 0<greenPotential d c (physicalStrip hd c (D,j.val)) by rw[physicalStrip_green hd hc (q:=(D,j.val)) hD];exact hD)).2
      refine ⟨(D,0),⟨hD,hA0,hB0⟩,?_⟩
      exact ((physicalStrip_fibers hd hc (q:=(D,0)) (q':=(D,j.val)) hD hD).2
        ⟨rfl,(j.val:ℤ),by push_cast;ring⟩)
    obtain ⟨x,k,hxF,hL,hR,hzP,hBij⟩:=actual_sector_iterated_pullback_at_point hd hc R.AB R.B1 R.Al R.Bl hCrit hReg s z hzF
    let A':ℝ:=(R.A+(k:ℝ))/D
    let B':ℝ:=(R.B+(k:ℝ))/D
    have hAB':A'<B':=(div_lt_div_iff_of_pos_right hD).2 (by linarith[R.AB])
    have hD1:1≤D:=one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))
    have hB1':B'<A'+1:=by
      have hW:(R.B-R.A)/D<1:=(div_lt_one hD).2 (by linarith[R.B1])
      have he:B'-A'=(R.B-R.A)/D:=by dsimp[A',B'];ring
      linarith
    have hL':Tendsto (fun t=>physicalStrip hd c (t,A')) (𝓝[>] 0) (𝓝 x):=by simp only[physicalStrip_eq_angle_ray];exact hL
    have hR':Tendsto (fun t=>physicalStrip hd c (t,B')) (𝓝[>] 0) (𝓝 x):=by simp only[physicalStrip_eq_angle_ray];exact hR
    have hzPos:0<greenPotential d c z:=by dsimp[z];rw[physicalStrip_green hd hc (q:=(1,j.val/D)) one_pos];norm_num
    obtain ⟨⟨u,v⟩,⟨hu,hv⟩,he⟩:=(exterior_mem_sector_iff hd hc hAB' hB1' hL' hR' hzPos).1 hzP
    obtain ⟨l,hl⟩:=((physicalStrip_fibers hd hc (q:=(1,j.val/D)) (q':=(u,v)) one_pos hu).1 he.symm).2
    change v=j.val/D+(l:ℝ) at hl
    rw[hl] at hv
    have hEqD:(D:ℝ)=(d^s:ℕ):=by norm_num[D]
    let n:ℤ:=(j.val:ℤ)+(d^s:ℕ)*l-k
    have hn:(n:ℝ)=j.val+D*l-k:=by dsimp[n];push_cast; rfl
    have hvL:R.A<(n:ℝ):=by
      have h:=mul_lt_mul_of_pos_right hv.1 hD
      dsimp[A'] at h;rw[div_mul_cancel₀ _ hD.ne',add_mul,div_mul_cancel₀ _ hD.ne'] at h
      rw[hn];linarith
    have hvR:(n:ℝ)<R.B:=by
      have h:=mul_lt_mul_of_pos_right hv.2 hD
      dsimp[B'] at h;rw[div_mul_cancel₀ _ hD.ne',add_mul,div_mul_cancel₀ _ hD.ne'] at h
      rw[hn];linarith
    have hn0:n=0:=by
      have h1:-1<(n:ℝ):=by linarith[R.B1,hB0]
      have h2:(n:ℝ)<1:=by linarith[R.B1,hA0]
      have h1':(-1:ℤ)<n:=by exact_mod_cast h1
      have h2':n<1:=by exact_mod_cast h2
      omega
    have hKj:(k:ℝ)=j.val+D*l:=by rw[hn0] at hn;push_cast at hn;linarith
    let a:ℝ:=(R.A+j.val)/D
    let b:ℝ:=(R.B+j.val)/D
    have ha:A'=a+l:=by dsimp[A',a];rw[hKj,show R.A+(j.val+D*l)=R.A+j.val+D*l by ring,add_div];rw[mul_div_cancel_left₀ _ hD.ne']
    have hb:B'=b+l:=by dsimp[B',b];rw[hKj,show R.B+(j.val+D*l)=R.B+j.val+D*l by ring,add_div];rw[mul_div_cancel_left₀ _ hD.ne']
    have hLa:a∈landingAngles d hd c x:=by
      have e:=landingAngles_add_int hL (-l)
      change A'+(-l:ℤ)∈landingAngles d hd c x at e
      push_cast at e;simpa only[ha,add_neg_cancel_right] using e
    have hLb:b∈landingAngles d hd c x:=by
      have e:=landingAngles_add_int hR (-l)
      change B'+(-l:ℤ)∈landingAngles d hd c x at e
      push_cast at e;simpa only[hb,add_neg_cancel_right] using e
    have hEq:inside hd c x A' B'=inside hd c x a b:=by
      rw[ha,hb]
      exact gapSector_int_shift hd c x a b l
    have hAB:a<b:=by linarith[ha,hb,hAB']
    have hB1:b<a+1:=by linarith[ha,hb,hB1']
    refine ⟨⟨x,a,b,hAB,hB1,hLa,hLb⟩,rfl,rfl,hxF,?_,?_⟩
    · change z∈inside hd c x a b;rw[←hEq];exact hzP
    · change BijOn F (inside hd c x a b) R.reg;rw[←hEq];exact hBij
  choose P hP using hP
  have hPI:Injective (fun j=>(P j).x):=by
    intro i j he
    change (P i).x=(P j).x at he
    have hRegP:cycleMultiplier d c (P i).x s≠0:=by
      intro h
      obtain ⟨r,hr,h0⟩:=(cycleMultiplier_eq_zero_iff hd c (P i).x s).1 h
      have hR:f^[s] (P i).x=R.x:=(hP i).2.2.1
      change f^[r] (P i).x=0 at h0
      have hEq:f^[s-r-1] c=R.x:=by
        have hh:f 0=c:=by change (0:ℂ)^d+c=c;rw[zero_pow (by omega:d≠0),zero_add]
        calc
          f^[s-r-1] c=f^[s-r-1] (f 0):=congrArg _ hh.symm
          _=f^[s-r-1+1] 0:=by rw[iterate_succ_apply]
          _=f^[s-r-1+1] (f^[r] (P i).x):=congrArg _ h0.symm
          _=f^[s] (P i).x:=by rw[←iterate_add_apply,show s-r-1+1+r=s by omega]
          _=R.x:=hR
      exact hReg _ hEq
    have hPower(k:Fin (d^s)):(phaseAngle (P k).A)^(d^s)=phaseAngle R.A:=by
      rw[←phaseAngle_pow,(hP k).1]
      have hDR:((d^s:ℕ):ℝ)=D:=by norm_num[D]
      rw[hDR,mul_div_cancel₀ _ hD.ne']
      simpa only[Int.cast_natCast] using phaseAngle_add_int R.A (k.val:ℤ)
    have heq:=landing_power_injective hd (globalChart d hd) hc hRegP
      (norm_phaseAngle (P i).A) (norm_phaseAngle (P j).A) (P i).Al (he.symm ▸ (P j).Al)
      ((hPower i).trans (hPower j).symm)
    obtain ⟨l,hl⟩:=phaseAngle_eq_iff.1 heq
    rw[(hP i).1,(hP j).1] at hl
    have he':(i.val:ℝ)=j.val+D*l:=by
      have h:=congrArg (fun x:ℝ=>x*D) hl
      rw[div_mul_cancel₀ _ hD.ne',add_mul,div_mul_cancel₀ _ hD.ne'] at h;linarith
    have hDR:((d^s:ℕ):ℝ)=D:=by norm_num[D]
    have h1:(i.val:ℝ)<D:=by rw[←hDR];exact_mod_cast i.isLt
    have h2:(j.val:ℝ)<D:=by rw[←hDR];exact_mod_cast j.isLt
    have hi0:0≤(i.val:ℝ):=by positivity
    have hj0:0≤(j.val:ℝ):=by positivity
    have hl0:l=0:=by
      have hL:(-1:ℝ)<l:=by
        by_contra! hh
        have h:=mul_le_mul_of_nonneg_left hh hD.le
        linarith
      have hR:(l:ℝ)<1:=by
        by_contra! hh
        have h:=mul_le_mul_of_nonneg_left hh hD.le
        linarith
      have hLi:(-1:ℤ)<l:=by exact_mod_cast hL
      have hRi:l<(1:ℤ):=by exact_mod_cast hR
      omega
    rw[hl0,Int.cast_zero,mul_zero,add_zero] at he'
    exact Fin.ext (by exact_mod_cast he')
  refine ⟨P,hPI,fun j=>⟨(hP j).1,(hP j).2.1,(hP j).2.2.1,?_,?_,?_,(hP j).2.2.2.1,(hP j).2.2.2.2⟩⟩
  · change F (P j).x∈E
    rw[(hP j).2.2.1];exact hx
  · exact disjoint_left.2 (fun z hz hzR=>disjoint_left.1 hDis hz ((hP j).2.2.2.2.mapsTo hzR))
  · exact actual_disjoint_sector_sole_contact hc hKG (P j)
      (show F (P j).x∈E from (hP j).2.2.1.symm ▸ hx)
      (disjoint_left.2 (fun z hz hzR=>disjoint_left.1 hDis hz ((hP j).2.2.2.2.mapsTo hzR)))

end GeneralMultibrot.ActualDLFullInverseMarkerSectors
