/- General degree angular-cycle closing theorem with literal cyclic
angle families, exact critical full-root relation and the exact
positive-phase image maps. Disjointness enters only as ordinary
nonalternation of the closed families. Produces actual fixed endpoints
of one critical gap, by the elementary length argument. -/
module
public import GeneralMultibrot.ActualPrimitiveTightAngularSpan
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualPrimitiveUnlinkedGapContainment GeneralMultibrot.ActualPrimitiveAngularGapSpan
open GeneralMultibrot.ActualPrimitiveCriticalMajorGap GeneralMultibrot.ActualPrimitivePositivePhaseGapImage
open GeneralMultibrot.ActualPrimitivePeriodicMajorReturn GeneralMultibrot.ActualPrimitiveTightAngularSpan
namespace GeneralMultibrot.ActualPrimitiveAngularCycleMajor
set_option maxHeartbeats 5000000

theorem actual_angular_cycle_periodic_major {d p:ℕ}(hd:2≤d)(hp:2≤p)
    (S:ℕ→Set ℂ)(hClose:S p=S 0)
    (hClosed:∀i≤p,IsClosed (S i))(hInf:∀i≤p,(S i).Infinite)
    (hUnit:∀i≤p,S i⊆{z:ℂ|‖z‖=1})
    (hRoot:S 0=(fun z:ℂ=>z^d)⁻¹'S 1)
    (hImage:∀i<p,(fun z:ℂ=>z^d) ''S i=S (i+1))
    (hNo:∀i,0 < i → i<p→∀a b c d:ℝ,a<b→b<c→c<d→d<a+1→
      phaseAngle a∈S 0→phaseAngle b∈S i→phaseAngle c∈S 0→phaseAngle d∈S i→False):
    ∃a b:ℝ,AngleGap (S 0) a b∧b<a+1∧
      (phaseAngle a)^(d^p)=phaseAngle a∧(phaseAngle b)^(d^p)=phaseAngle b:=by
  classical
  have hd0:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hdR:2≤(d:ℝ):=by exact_mod_cast hd
  have hd2:1/(d:ℝ)≤1/2:=one_div_le_one_div_of_le (by norm_num) hdR
  have hRot:∀t:ℝ,phaseAngle t∈S 0→phaseAngle (t+1/(d:ℝ))∈S 0:=by
    intro t ht
    rw[hRoot] at ht ⊢
    change (phaseAngle (t+1/(d:ℝ)))^d∈S 1
    rw[←phaseAngle_pow,show (d:ℝ)*(t+1/(d:ℝ))=(d:ℝ)*t+1 by field_simp <;> ring,
      show (d:ℝ)*t+1=(d:ℝ)*t+((1:ℤ):ℝ) by norm_num,phaseAngle_add_int,phaseAngle_pow]
    exact ht
  have hContaining:∀i,0 < i → i<p→∃a b:ℝ,AngleGap (S 0) a b∧S i⊆phaseAngle ''Icc a b:=by
    intro i hi hip
    obtain ⟨t,htB,htA⟩:=actual_infinite_unlinked_has_outside (hInf i hip.le) (hUnit i hip.le)
      (hNo i hi hip)
    obtain ⟨a,b,hat,htb,hl,ha,hb,hGap,hSub⟩:=actual_unlinked_closed_family_inside_gap
      (hClosed 0 (by omega)) (hUnit 0 (by omega)) (hUnit i hip.le) (hInf 0 (by omega)).nonempty htB htA
      (hNo i hi hip)
    exact ⟨a,b,⟨hat.trans htb,hl,ha,hb,hGap⟩,hSub⟩
  obtain ⟨a,b,G,hSub⟩:=hContaining 1 one_pos (by omega)
  obtain ⟨l,r,hal,hlr,hrb,hl,hr,hT⟩:=actual_tight_angle_span (hClosed 1 (by omega))
    (hInf 1 (by omega)) hSub
  have hWidth:r-l≤1/(d:ℝ):=by
    have h:=actual_periodic_root_gap_length hd hRot G.lt G.left G.empty
    linarith
  have hShort:r-l≤1/2:=hWidth.trans hd2
  let t:ℝ:=(1-(r-l))/(d:ℝ)
  have ht:0<t:=by dsimp[t];exact div_pos (by linarith) hd0
  have htD:t<1/(d:ℝ):=by dsimp[t];exact (div_lt_div_iff_of_pos_right hd0).2 (by linarith)
  have hGapBound:∀a b,AngleGap (S 0) a b→b-a≤t:=by
    intro a b G
    rcases actual_critical_gap_lengths hd hRoot hlr.le hShort hT hl hr G with h|h
    · exact h.trans ((div_le_div_iff_of_pos_right hd0).2 (by linarith))
    · exact h.le
  have hShort':r-l<1/2:=by
    have h:=hGapBound a b G
    have hh:r-l≤t:=by linarith
    have hD:1-(r-l)≥(d:ℝ)*(r-l):=by
      dsimp[t] at hh
      have h:=(le_div_iff₀ hd0).1 hh
      linarith
    nlinarith [mul_nonneg (show 0≤(d:ℝ)-2 by linarith) (sub_nonneg.mpr hlr.le)]
  have hSpans:∀i,0 < i → i<p→∃l' r':ℝ,l'<r'∧r'-l'≤t∧phaseAngle l'∈S i∧phaseAngle r'∈S i∧
      S i⊆phaseAngle ''Icc l' r':=by
    intro i hi hip
    obtain ⟨a',b',G',hSub'⟩:=hContaining i hi hip
    obtain ⟨l',r',hal',hlr',hrb',hl',hr',hSpan⟩:=actual_tight_angle_span (hClosed i hip.le)
      (hInf i hip.le) hSub'
    exact ⟨l',r',hlr',by linarith[hGapBound a' b' G'],hl',hr',hSpan⟩
  have hShortBound:∀i≤p,∀a b:ℝ,AngleGap (S i) a b→shortGapLength a b≤t:=by
    intro i hip a b Gi
    by_cases hi:i=0
    · subst i
      exact (min_le_left _ _).trans (hGapBound a b Gi)
    by_cases h:p=i
    · subst i
      rw[hClose] at Gi
      exact (min_le_left _ _).trans (hGapBound a b Gi)
    have hi0:0 < i :=Nat.pos_of_ne_zero hi
    have hlt:i<p:=lt_of_le_of_ne hip (Ne.symm h)
    obtain ⟨l',r',hlr',hWt,hl',hr',hSub'⟩:=hSpans i hi0 hlt
    exact (actual_short_gap_bound_from_span hlr'.le (by linarith[htD.trans_le hd2,hWt]) hSub' hl' hr' Gi).trans hWt
  have hStep:∀i<p,∀a b:ℝ,AngleGap (S i) a b→
    ∃q:ℝ×ℝ,AngleGap (S (i+1)) q.1 q.2∧
      phaseAngle q.1=(phaseAngle a)^d∧phaseAngle q.2=(phaseAngle b)^d∧
      shortGapLength q.1 q.2=min ((d:ℝ)*shortGapLength a b) (1-(d:ℝ)*shortGapLength a b):=by
    intro i hip a b Gi
    by_cases hi:i=0
    · subst i
      have hG:=actual_critical_gap_image hd hRoot Gi
      have hL:b-a≤1/2:=(actual_periodic_root_gap_length hd hRot Gi.lt Gi.left Gi.empty).trans hd2
      refine ⟨((d:ℝ)*a,(d:ℝ)*b),hG,phaseAngle_pow a d,phaseAngle_pow b d,?_⟩
      have he:shortGapLength a b=b-a:=min_eq_left (by linarith)
      rw[he]
      unfold shortGapLength
      rw[show (d:ℝ)*b-(d:ℝ)*a=(d:ℝ)*(b-a) by ring]
    · obtain ⟨l',r',hlr',hWt,hl',hr',hSub'⟩:=hSpans i (Nat.pos_of_ne_zero hi) hip
      obtain ⟨A,B,hG,hA,hB,hlen⟩:=actual_positive_phase_gap_image hd (hImage i hip) hlr'.le
        (hWt.trans_lt htD) hSub' hl' hr' Gi
      exact ⟨(A,B),hG,hA,hB,hlen⟩
  let X(i:ℕ):= {q:ℝ×ℝ//i≤p→AngleGap (S i) q.1 q.2}
  let x0:X 0:=⟨(r/(d:ℝ),(l+1)/(d:ℝ)),fun _=>actual_critical_major_gap hd hRoot hlr.le hShort hT hl hr⟩
  let next(i:ℕ)(x:X i):X (i+1):=
    if h:i<p then
      let hEx:=hStep i h x.val.1 x.val.2 (x.2 h.le)
      ⟨Classical.choose hEx,fun _=>(Classical.choose_spec hEx).1⟩
    else ⟨(0,0),by intro h';omega⟩
  let Xall:(i:ℕ)→X i:=Nat.rec (motive:=X) x0 next
  let a₀(i:ℕ):ℝ:=(Xall i).1.1
  let b₀(i:ℕ):ℝ:=(Xall i).1.2
  have hAllG:∀i≤p,AngleGap (S i) (a₀ i) (b₀ i):=fun i hi=>(Xall i).2 hi
  have hAllStep:∀i<p,phaseAngle (a₀ (i+1))=(phaseAngle (a₀ i))^d∧
      phaseAngle (b₀ (i+1))=(phaseAngle (b₀ i))^d∧
      shortGapLength (a₀ (i+1)) (b₀ (i+1))=min ((d:ℝ)*shortGapLength (a₀ i) (b₀ i))
        (1-(d:ℝ)*shortGapLength (a₀ i) (b₀ i)):=by
    intro i hi
    dsimp only[a₀,b₀]
    rw[show Xall (i+1)=next i (Xall i) from rfl]
    simp only[next,dif_pos hi]
    exact (Classical.choose_spec (hStep i hi (Xall i).1.1 (Xall i).1.2 ((Xall i).2 hi.le))).2
  have hEnd:AngleGap (S 0) (a₀ p) (b₀ p):=hClose ▸ hAllG p le_rfl
  obtain ⟨hMajor,hA,hB⟩:=actual_periodic_returned_major hd (by omega:p>0) hRoot hlr hShort' hT hl hr a₀ b₀
    ⟨rfl,rfl⟩ hEnd (fun i hi=>hShortBound i hi _ _ (hAllG i hi))
    (fun i hi=>(hAllStep i hi).2.2) (fun i hi=>(hAllStep i hi).1)
    (fun i hi=>(hAllStep i hi).2.1)
  have hlt:b₀ p-a₀ p<1:=by
    rw[hMajor]
    exact htD.trans_le (hd2.trans (by norm_num))
  exact ⟨a₀ p,b₀ p,hEnd,by linarith,hA,hB⟩

end GeneralMultibrot.ActualPrimitiveAngularCycleMajor
