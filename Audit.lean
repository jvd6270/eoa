import TorusEoA

-- Kernel-dependency audit for the TorusEoA declarations.
-- Only propext, Classical.choice, and Quot.sound are expected.

-- Planar.lean
#print axioms TorusEoA.euclNorm_nonneg
#print axioms TorusEoA.euclNorm_add_le
#print axioms TorusEoA.norm_le_euclNorm
#print axioms TorusEoA.euclNorm_le_sqrt_two_mul_norm
#print axioms TorusEoA.abs_det_le_euclNorm_apply_mul
#print axioms TorusEoA.abs_euclNorm_apply_sub_le
#print axioms TorusEoA.abs_log_sub_log_le

-- LiftMap.lean
#print axioms TorusEoA.TorusClose.trans
#print axioms TorusEoA.LiftMap.fderiv_add_lat
#print axioms TorusEoA.LiftMap.exists_bound
#print axioms TorusEoA.LiftMap.uniform_fderiv
#print axioms TorusEoA.LiftMap.torus_lipschitz
#print axioms TorusEoA.near_comp
#print axioms TorusEoA.wordLift_toFun
#print axioms TorusEoA.near_word
#print axioms TorusEoA.abs_det_fderiv_wordMap

-- Openness.lean
#print axioms TorusEoA.exists_pos_forall_of_fintype
#print axioms TorusEoA.word_log_stable
#print axioms TorusEoA.expandingOnAverage_C1_open

-- Main.lean
#print axioms TorusEoA.openness

-- Round 2: Bundle.lean
#print axioms TorusEoA.mem_lattice_iff
#print axioms TorusEoA.lattice_isClosed
#print axioms TorusEoA.tproj_eq_iff
#print axioms TorusEoA.continuous_descend
#print axioms TorusEoA.stretch_comp
#print axioms TorusEoA.apply_ne_zero_of_abs_det
#print axioms TorusEoA.ConservativeMap.continuous_bundleMap
#print axioms TorusEoA.ConservativeMap.continuous_gamma
#print axioms TorusEoA.ConservativePair.wordStretch_tproj
#print axioms TorusEoA.ConservativePair.sum_wordStretch
#print axioms TorusEoA.ConservativePair.expandingOnAverage_of_bundle

-- Round 2: Stationary.lean
#print axioms TorusEoA.integral_markovDual
#print axioms TorusEoA.integral_cesaroMeasure
#print axioms TorusEoA.exists_uniform_drift

-- Round 2: StationaryLift.lean
#print axioms TorusEoA.map_cesaroAvg
#print axioms TorusEoA.isStationary_of_mapClusterPt
#print axioms TorusEoA.exists_stationary_lift
#print axioms TorusEoA.exists_stationary_lift_prod

-- Round 2: CommonLift.lean
#print axioms TorusEoA.exists_uniform_defect
#print axioms TorusEoA.abs_integral_comp_sub_le
#print axioms TorusEoA.le_two_sqrt_entropy

-- Round 2: EntropyLower.lean
#print axioms TorusEoA.map_le_two_smul
#print axioms TorusEoA.relEntropy_nonneg
#print axioms TorusEoA.exists_walkEntropy_lower_bound

-- Round 2: Criterion.lean
#print axioms TorusEoA.ConservativePair.expandingOnAverage_of_drift_pos
#print axioms TorusEoA.ConservativePair.exists_entropy_lower_bound
#print axioms TorusEoA.ConservativePair.exists_stationaryLift

-- Round 2: Walk.lean
#print axioms TorusEoA.integral_bernoulli_prefix
#print axioms TorusEoA.ConservativePair.integral_S
#print axioms TorusEoA.ConservativePair.integral_iterate_drift
#print axioms TorusEoA.ConservativePair.integral_prod_S
#print axioms TorusEoA.ConservativePair.exists_abs_S_le
#print axioms TorusEoA.ConservativePair.le_drift_of_ae_le_liminf

-- Round 2: SkewProduct.lean
#print axioms TorusEoA.map_skewSplit_bernoulli
#print axioms TorusEoA.ConservativePair.measurable_skew
#print axioms TorusEoA.ConservativePair.measurePreserving_skew

-- Round 2: TwoCrit.lean
#print axioms TorusEoA.ConservativePair.expandingOnAverage_of_ae_liminf_pos

-- Round 2: EntropyAdd.lean
#print axioms TorusEoA.map_comp_eq_withDensity
#print axioms TorusEoA.relEntropy_comp
#print axioms TorusEoA.sum_map_wordComp
#print axioms TorusEoA.average_relEntropy_wordComp

-- Round 3: Dichotomy.lean
#print axioms TorusEoA.cross_map
#print axioms TorusEoA.exists_unit_small
#print axioms TorusEoA.euclNorm_apply_le_decomp
#print axioms TorusEoA.vector_dichotomy

-- Round 3: BundleEquiv.lean
#print axioms TorusEoA.ConservativeMap.abs_det_fderiv_inv
#print axioms TorusEoA.ConservativeMap.inv_bundleMap_bundleMap
#print axioms TorusEoA.ConservativeMap.bundleMap_inv_bundleMap

-- Round 3: EntropyBundle.lean
#print axioms TorusEoA.ConservativePair.average_relEntropy_words

-- Round 3: ShannonCount.lean
#print axioms TorusEoA.sum_mul_log_sub_le
#print axioms TorusEoA.shannon_sub_shannon_map_le

-- Round 3: Restrict.lean
#print axioms TorusEoA.ConservativePair.section_zero_one
#print axioms TorusEoA.ConservativePair.exists_stationary_restrict

-- Round 3: PartitionKL.lean
#print axioms TorusEoA.tendsto_integral_abs_cellMean_sub
#print axioms TorusEoA.tendsto_partitionKL

-- Round 3: Rates.lean
#print axioms TorusEoA.ConservativePair.wordDer_append
#print axioms TorusEoA.ConservativePair.logNorm_add_le
#print axioms TorusEoA.ConservativePair.exists_abs_logNorm_le
#print axioms TorusEoA.ConservativePair.topRate_skew
#print axioms TorusEoA.ConservativePair.measurable_topRate
#print axioms TorusEoA.ConservativePair.ae_tendsto_topRate
#print axioms TorusEoA.ConservativePair.S_eq_stretch

-- Round 3: Reduce.lean
#print axioms TorusEoA.ConservativePair.isStationary_map_fst
#print axioms TorusEoA.ConservativePair.ae_le_topRate
#print axioms TorusEoA.ConservativePair.wordDer_prefixWord
#print axioms TorusEoA.ConservativePair.expandingOnAverage_of_criteria

-- Round 3: BundlePartition.lean
#print axioms TorusEoA.measurableSet_cellIdx
#print axioms TorusEoA.dist_le_of_cellIdx_eq

-- Round 3: GridCount.lean
#print axioms TorusEoA.ncard_grid_le
#print axioms TorusEoA.dist_toDir_apply_le

-- Round 3: EntropyUpper.lean
#print axioms TorusEoA.average_partitionKL
#print axioms TorusEoA.mul_walkEntropy_le_of_count

-- Round 3: WordCM.lean
#print axioms TorusEoA.ConservativeMap.bundleMap_comp
#print axioms TorusEoA.ConservativePair.bundleMap_wordCM
#print axioms TorusEoA.ConservativePair.inv_wordComp

-- Round 3: EntropyLimit.lean
#print axioms TorusEoA.ConservativePair.entropyUpperBound_of_words

-- Round 3: DirCount.lean, BaseCount.lean, DerivLipschitz.lean
#print axioms TorusEoA.ncard_dirIdx_image_le
#print axioms TorusEoA.ncard_baseIdx_image_le
#print axioms TorusEoA.ConservativeMap.exists_lipschitz_derT

-- Round 3: CellCount.lean, FiniteWord.lean, SectionThree.lean
#print axioms TorusEoA.ConservativePair.eventually_log_preimageCount_le
#print axioms TorusEoA.ConservativePair.norm_inv_derT_le
#print axioms TorusEoA.ConservativePair.finite_word_bound_of_count
#print axioms TorusEoA.ConservativePair.finite_word_bound
#print axioms TorusEoA.ConservativePair.entropyUpperBound
#print axioms TorusEoA.ConservativePair.expandingOnAverage_of_twoCriteria

-- Round 4: SignedWord.lean
#print axioms TorusEoA.ConservativePair.map_inv_bundleMap_of_map
#print axioms TorusEoA.ConservativePair.map_signedCM_of_commonLift

-- Round 4: Disks.lean
#print axioms TorusEoA.measure_badSet_le
#print axioms TorusEoA.ae_measure_ball_ge
#print axioms TorusEoA.ae_exists_doubling_radius

-- Round 4: Disintegration.lean
#print axioms TorusEoA.ConservativeMap.map_bundleMap_compProd
#print axioms TorusEoA.ConservativeMap.condKernel_map_bundleMap

-- Round 4: IterReturn.lean
#print axioms TorusEoA.norm_prod_sub_pow_le
#print axioms TorusEoA.iterate_returns

-- Round 4: Differentiation.lean
#print axioms TorusEoA.measure_goodMaxSet_le
#print axioms TorusEoA.ae_tendsto_mean_osc
#print axioms TorusEoA.abs_setAverage_sub_le

-- Round 4: SL2Invariance.lean
#print axioms TorusEoA.integral_Gf_eq_zero
#print axioms TorusEoA.mem_span_of_trace_zero
#print axioms TorusEoA.false_of_invariant_exp

-- Round 5: ReturnsIterate.lean, ExcludeAverage.lean, ExcludeFinal.lean, Exclude.lean
#print axioms TorusEoA.ConservativePair.returns_iterate_torus
#print axioms TorusEoA.integral_comp_clmDir_eq
#print axioms TorusEoA.ae_tendsto_mean_osc_all
#print axioms TorusEoA.false_of_integral_invariant_exp
#print axioms TorusEoA.ConservativePair.ae_not_returnsAt
#print axioms TorusEoA.ConservativePair.noCommonLift_of_returns

-- Round 5: Rivals.lean, FrameBound.lean (T4)
#print axioms TorusEoA.measure_many_hits_le
#print axioms TorusEoA.norm_prodMap_le_of_stretch

-- Round 6: FreeWalk.lean (proves assumption E5)
#print axioms TorusEoA.integral_sumC_sq_le
#print axioms TorusEoA.tendsto_freeWalk_not_escaped

-- Round 6: StoppedWord.lean
#print axioms TorusEoA.StoppedWord.freeWalk_stopsAt_eq

-- Round 6: PackReturn.lean
#print axioms TorusEoA.ConservativeMap.exists_local_dist_le
#print axioms TorusEoA.ConservativePair.exists_card_nearReturn_le

-- Round 6: Reversible.lean (lem:rev, Kolmogorov form; replaces assumption E3)
#print axioms TorusEoA.OrthIncr.kolmogorov
#print axioms TorusEoA.ConservativePair.measurePreserving_revMap
#print axioms TorusEoA.ConservativePair.two_freeStretch_eq
#print axioms TorusEoA.ConservativePair.freeStretch_max_ge_le

-- Round 6: WalkPrefix.lean
#print axioms TorusEoA.ConservativePair.signedCM_redWord_derT
#print axioms TorusEoA.ConservativePair.exists_redWord_eq_drop

-- Round 6: SlowWords.lean (prop:slow, slow part)
#print axioms TorusEoA.ConservativePair.freeStretch_eq_log
#print axioms TorusEoA.ConservativePair.mem_slowStop_of_good
#print axioms TorusEoA.ConservativePair.tendsto_integral_slow

-- Round 6: Marks.lean (lem:marks, forward law)
#print axioms TorusEoA.ConservativePair.tendsto_blockLoss
#print axioms TorusEoA.ConservativePair.measure_hit_le
#print axioms TorusEoA.ConservativePair.tendsto_nonmarks

-- Round 7: AffineDensity.lean (lem:affine, items 1-2; ported from the coauthor surfaces project)
#print axioms TorusEoA.point_density_forward
#print axioms TorusEoA.point_density_inverse
#print axioms TorusEoA.abs_det_exp_traceless
#print axioms TorusEoA.affine_vector_density_forward
#print axioms TorusEoA.affine_vector_density_inverse
#print axioms TorusEoA.law_after_suffix

-- Round 7: Deletion.lean (lem:delete, abstract pointwise and integration steps; ported from the coauthor surfaces project)
#print axioms TorusEoA.Deletion.delete_eq
#print axioms TorusEoA.Deletion.isolated_occurrence
#print axioms TorusEoA.Deletion.delete_eq_kept
#print axioms TorusEoA.Deletion.product_comparison

-- Round 7: MarksSigned.lean (lem:marks, signed law)
#print axioms TorusEoA.ConservativePair.integral_nonmarksW_le
#print axioms TorusEoA.ConservativePair.tendsto_nonmarks_signed

-- Round 7: SlowProp.lean (prop:slow)
#print axioms TorusEoA.ConservativePair.integral_good_ge
#print axioms TorusEoA.ConservativePair.tendsto_integral_good

-- Round 7: FrameDensity.lean (lem:affine item 3, Haar measure on |det| = 1)
#print axioms TorusEoA.frameHaar_eq_pivot
#print axioms TorusEoA.frameHaar_rmul
#print axioms TorusEoA.frameHaar_lmul
#print axioms TorusEoA.frameHaar_box_le
#print axioms TorusEoA.measurePreserving_point_frame
#print axioms TorusEoA.frame_density_forward
#print axioms TorusEoA.frame_density_inverse

-- Round 8: Freeness.lean (lem:graph, last two paragraphs)
#print axioms TorusEoA.ConservativePair.exists_reduced_return
#print axioms TorusEoA.ConservativePair.countable_not_free
#print axioms TorusEoA.ConservativePair.measure_singleton_eq_zero
#print axioms TorusEoA.ConservativePair.ae_free

-- Round 8: Resonance.lean (lem:graph, resonances are Haar-null)
#print axioms TorusEoA.trace_pow_eq_eval
#print axioms TorusEoA.resPoly_ne_zero
#print axioms TorusEoA.frameHaar_trace_eq
#print axioms TorusEoA.frameHaar_badDet
#print axioms TorusEoA.frameHaar_resonance

-- Round 8: SchemeDeletion.lean (lem:delete, pointwise, for the factor scheme)
#print axioms TorusEoA.ConservativeMap.toStep_eq_of_tproj
#print axioms TorusEoA.run_map_toStep
#print axioms TorusEoA.FactorScheme.run_expandStep
#print axioms TorusEoA.FactorScheme.delete_pointwise
#print axioms TorusEoA.FactorScheme.delete_pointwise_signed
#print axioms TorusEoA.FactorScheme.frozenUS_toStep_eq
#print axioms TorusEoA.FactorScheme.frozenVS_toStep_eq

-- Round 8: DeleteMargin.lean (deletion margin from separation and the motion bound)
#print axioms TorusEoA.FactorScheme.far_piece0_of_far
#print axioms TorusEoA.FactorScheme.far_preS_false_of_far
#print axioms TorusEoA.FactorScheme.delete_pointwise_signed_of_far
#print axioms TorusEoA.FactorScheme.delete_pointwise_of_far

-- Round 8: DeleteProb.lean (lem:delete, probabilistic half)
#print axioms TorusEoA.paramLaw_split
#print axioms TorusEoA.paramLaw_eq_lintegral
#print axioms TorusEoA.delete_prob_lintegral
#print axioms TorusEoA.delete_prob
#print axioms TorusEoA.measure_pi_smul
#print axioms TorusEoA.delete_prob_density

-- Round 8: ShortLemma.lean (lem:short, comparison form)
#print axioms TorusEoA.volume_fibre_test
#print axioms TorusEoA.factorLaw_map_toEB
#print axioms TorusEoA.factor_terminal_test_le
#print axioms TorusEoA.short_product_bound

-- Round 9: LocalControl.lean (lem:local, abstract)
#print axioms TorusEoA.lc_drift_bound
#print axioms TorusEoA.localControl_pos
#print axioms TorusEoA.localControl_deriv
#print axioms TorusEoA.localControl_deriv2
#print axioms TorusEoA.localControl_lipschitz

-- Round 9: SchemeDeletionMulti.lean (lem:delete, several chosen factors; jet measurability)
#print axioms TorusEoA.FactorScheme.delete_pointwise_multi
#print axioms TorusEoA.FactorScheme.delete_pointwise_multi_of_far
#print axioms TorusEoA.FactorScheme.multiU_eq
#print axioms TorusEoA.FactorScheme.multiV_eq
#print axioms TorusEoA.FactorScheme.delete_pointwise_multi_none_of_far
#print axioms TorusEoA.FactorScheme.measurable_signedCM_torusMap
#print axioms TorusEoA.FactorScheme.measurable_signedCM_derT

-- Round 9: Directions.lean (lem:directions)
#print axioms TorusEoA.card_le_of_grid
#print axioms TorusEoA.exists_three_secants
#print axioms TorusEoA.exists_three_secants_euclidean

-- Round 9: ShortLemmaFinal.lean (lem:short, scheme instantiation)
#print axioms TorusEoA.FactorIndex.five_le_l_of_size_lt
#print axioms TorusEoA.FactorIndex.five_le_l_of_size_le
#print axioms TorusEoA.FactorScheme.factor_torusMap_affine
#print axioms TorusEoA.FactorScheme.factor_derT_affine
#print axioms TorusEoA.FactorScheme.multiU_act_eq
#print axioms TorusEoA.FactorScheme.short_scheme_bound
#print axioms TorusEoA.FactorScheme.dist_chi_gt_of_private

-- Round 9: ReturnsMatrix.lean (eq:trace, pivot boxes, step matrix for prop:returns)
#print axioms TorusEoA.trace_decomp_of_det_one
#print axioms TorusEoA.sqrt_one_sub_det_lipschitz
#print axioms TorusEoA.pivot_box_diam
#print axioms TorusEoA.step_matrix_decomp

-- Round 9: OrbitGraph.lean (lem:graph, combinatorics)
#print axioms TorusEoA.OrbitGraph.card_image_le_card_edges
#print axioms TorusEoA.OrbitGraph.card_vertices_le_card_edgeSet
#print axioms TorusEoA.OrbitGraph.exists_cancel_stepProd
#print axioms TorusEoA.OrbitGraph.stepProd_mul_eq_pow
#print axioms TorusEoA.OrbitGraph.card_edgeSet_configGraph_of_invariant
#print axioms TorusEoA.FactorScheme.multiU_derT_lower
#print axioms TorusEoA.FactorScheme.short_event_bound
#print axioms TorusEoA.FactorScheme.letterFarChi_of_private
#print axioms TorusEoA.FactorScheme.short_private_bound
#print axioms TorusEoA.OrbitGraph.card_inner_le
#print axioms TorusEoA.OrbitGraph.exists_period_of_card_le
#print axioms TorusEoA.OrbitGraph.exists_cancel_winding
#print axioms TorusEoA.OrbitGraph.exists_cancel_winding_stepProd
#print axioms TorusEoA.OrbitGraph.exists_period_edges_of_card_le
#print axioms TorusEoA.OrbitGraph.exists_cancel_winding_edges

-- Round 10: ShortLemmaMain.lean (lem:short, final form)
#print axioms TorusEoA.exists_core_centre
#print axioms TorusEoA.FactorScheme.short_private_bound_fin
#print axioms TorusEoA.FactorScheme.short_lemma

-- Round 10: TupleLemma.lean (lem:tuple core: frame product bound, scheme versions, box volume)
#print axioms TorusEoA.tuple_product_bound
#print axioms TorusEoA.tuple_product_bound_torus
#print axioms TorusEoA.FactorScheme.tuple_scheme_bound_signed
#print axioms TorusEoA.FactorScheme.tuple_private_bound
#print axioms TorusEoA.tuple_box_volume
#print axioms TorusEoA.tuple_box_torus_mass

-- Round 11: ContractNet.lean (lem:contractnet for almost every random pair)
#print axioms TorusEoA.FactorScheme.mem_relaxedSet_of_mem
#print axioms TorusEoA.FactorScheme.paramLaw_bad_le
#print axioms TorusEoA.FactorScheme.contractNet

-- Round 11: NoNegative.lean (lem:rivals for tuples, prop:nonneg)
#print axioms TorusEoA.ConservativePair.tupleRivalsHolds
#print axioms TorusEoA.ConservativePair.earlyPrivateHolds_of_rivals
#print axioms TorusEoA.lintegral_pow_le_of_prob
#print axioms TorusEoA.ConservativePair.noNegative
#print axioms TorusEoA.FactorScheme.noNegative_ae

-- Round 11: GraphGrid.lean (lem:graph, eq:gridjets and rounding)
#print axioms TorusEoA.FactorScheme.tuple_scheme_bound_multi
#print axioms TorusEoA.FactorScheme.onestep_edge_bound
#print axioms TorusEoA.FactorScheme.gridjets_fixed
#print axioms TorusEoA.FactorScheme.gridjets_union
#print axioms TorusEoA.FactorScheme.exactSol_subset_gridUnion

-- Round 11: GraphAE.lean (lem:graph: e > v exclusion, no finite joint orbit)
#print axioms TorusEoA.FactorScheme.paramLaw_exactSol_eq_zero
#print axioms TorusEoA.FactorScheme.ae_not_exactSol
#print axioms TorusEoA.FactorScheme.ae_not_hasFiniteJointOrbit

-- Round 11: FixFinite.lean (fixed point sets are finite under nondegeneracy)
#print axioms TorusEoA.ConservativeMap.fix_finite
#print axioms TorusEoA.ConservativePair.fixNondegenerate_of_injective

-- Round 11: Select.lean (lem:select; prop:tree reduced to excluding witnesses)
#print axioms TorusEoA.ConservativePair.exists_selectWitness
#print axioms TorusEoA.ConservativePair.treeLossBound_of_noSelect

-- Round 11: GraphResonance.lean (lem:graph: general Borel tests, matrix rounding, closed null sets)
#print axioms TorusEoA.le_const_mul_pi_of_rect
#print axioms TorusEoA.FactorScheme.gridjets_union_pi
#print axioms TorusEoA.FactorScheme.exactSolIn_subset_gridUnion
#print axioms TorusEoA.FactorScheme.ae_not_exactSolIn
#print axioms TorusEoA.isClosed_resCycle

-- Round 11: TupleLemmaMain.lean (lem:tuple, final form)
#print axioms TorusEoA.FactorScheme.factor_ne_of_private_signed
#print axioms TorusEoA.FactorScheme.tuple_lemma

-- Round 11: TreeAE.lean (prop:tree: rounding, union bound, Borel-Cantelli; per-test bound pending)
#print axioms TorusEoA.FactorScheme.letterLipschitz
#print axioms TorusEoA.ConservativePair.selectTest_round
#print axioms TorusEoA.FactorScheme.treeLossBound_ae_of_bound

-- Round 11: GraphNondeg.lean (lem:graph: cycle resonance null, a.s. exclusion, assembly given the bridge)
#print axioms TorusEoA.pi_resCycle_null
#print axioms TorusEoA.FactorScheme.ae_no_resonant_exactSol
#print axioms TorusEoA.FactorScheme.graph_ae_of_bridge

-- Round 11: TreeBound.lean (point-only scheme bound for prop:tree)
#print axioms TorusEoA.factorPoint_ball_le
#print axioms TorusEoA.FactorScheme.point_scheme_bound
#print axioms TorusEoA.FactorScheme.point_scheme_bound_comp

-- Round 11: GraphBridge.lean, GraphFree.lean (lem:graph complete; prop:nonneg needs only prop:tree)
#print axioms TorusEoA.ConservativePair.derT_take_eq_stepProd
#print axioms TorusEoA.ConservativePair.degenerate_bridge
#print axioms TorusEoA.FactorScheme.graph_ae
#print axioms TorusEoA.FactorScheme.free_ae
#print axioms TorusEoA.FactorScheme.noNegative_ae_of_tree

-- Round 12: TreeFinal.lean (prop:tree per-test bound)
#print axioms TorusEoA.FactorScheme.relaxed_test_bound

-- Round 12: TreeLoss.lean, NoNegativeFinal.lean (prop:tree a.e.; prop:nonneg a.e. unconditionally)
#print axioms TorusEoA.FactorScheme.treeLossBound_ae
#print axioms TorusEoA.FactorScheme.noNegative_ae_final

-- Round 12: BoxProp.lean (prop:box given LocalNet; signed lem:rivals)
#print axioms TorusEoA.FactorScheme.signedRivals
#print axioms TorusEoA.FactorScheme.Z_ae
#print axioms TorusEoA.FactorScheme.bridgeAt_of
#print axioms TorusEoA.FactorScheme.box_ae_of_local

-- Round 12: Density.lean (density from schemes; target from its two remaining inputs)
#print axioms TorusEoA.density_of_schemes
#print axioms TorusEoA.target_of_schemes

-- Round 12: ExpandingAE.lean (a.e. expansion given no common lift a.e.)
#print axioms TorusEoA.FactorScheme.expanding_ae_of_noCommonLift
#print axioms TorusEoA.ae_frequently_half_le

-- Round 12: LocalNet.lean (lem:local for slow signed paths; prop:box a.e.)
#print axioms TorusEoA.FactorScheme.local_det
#print axioms TorusEoA.FactorScheme.localNet
#print axioms TorusEoA.FactorScheme.box_ae

-- Round 12 (T6 R1): SecondDeriv.lean (chain rules for C2 bounds)
#print axioms TorusEoA.norm_sub_fderiv_comp_le
#print axioms TorusEoA.norm_fderiv_fderiv_comp_le
#print axioms TorusEoA.norm_sub_fderiv_compList_le
#print axioms TorusEoA.norm_sub_fderiv_inv_le_of_det
#print axioms TorusEoA.norm_symm_le_two_mul

-- Round 12 (T6 R1): Flow.lean (E4 statement; flow consequences proved from Mathlib)
#print axioms TorusEoA.IsFlow.unique
#print axioms TorusEoA.IsFlow.add_apply
#print axioms TorusEoA.IsFlow.apply_of_notMem_tsupport
#print axioms TorusEoA.IsFlow.apply_eq_exp
#print axioms TorusEoA.IsFlow.continuous_param
#print axioms TorusEoA.FlowStatement.exists_isFlow

-- Round 13: ReturnsProp.lean (prop:returns: coarse boxes, packing, three steps, ReturnsAt from scale estimates)
#print axioms TorusEoA.exists_separated_words
#print axioms TorusEoA.exists_three_steps
#print axioms TorusEoA.FactorScheme.frequently_three_jet_steps
#print axioms TorusEoA.ConservativePair.returnsAt_of_scales

-- Round 13 (T6 R2): InfiniteComp.lean (forward infinite composition, C2 limit)
#print axioms TorusEoA.InfiniteComp.NearIdSeq.tendstoUniformly_fwd
#print axioms TorusEoA.InfiniteComp.NearIdSeq.contDiff_fwdLim
#print axioms TorusEoA.InfiniteComp.NearIdSeq.norm_sub_fderiv_fwdLim_le
#print axioms TorusEoA.InfiniteComp.NearIdSeq.fwdLim_eq_tail_comp
#print axioms TorusEoA.InfiniteComp.NearIdSeq.norm_fderiv_fderiv_fwdLim_comp_sub_le

-- Round 13 (T6 R1): Hamiltonian.lean (disk fields: smooth, compact support, divergence-free, affine on the core)
#print axioms TorusEoA.contDiff_hamX
#print axioms TorusEoA.trace_fderiv_hamX
#print axioms TorusEoA.hamX_of_sqNorm_lt
#print axioms TorusEoA.fieldE_core_mulVec
#print axioms TorusEoA.fieldB_core
#print axioms TorusEoA.fieldE_bounds

-- Round 13 (T6 R3): InfiniteCompInv.lean (inverse limit, C2 inverse, det, equivariance, ConservativeMap packaging, joint continuity)
#print axioms TorusEoA.InfiniteComp.NearIdSeq.fwdLimHomeomorph
#print axioms TorusEoA.InfiniteComp.NearIdSeq.contDiff_bwdLim
#print axioms TorusEoA.InfiniteComp.NearIdSeq.abs_det_fderiv_fwdLim
#print axioms TorusEoA.InfiniteComp.NearIdSeq.bwdLim_add_lat
#print axioms TorusEoA.InfiniteComp.NearIdSeq.fwdLimCM
#print axioms TorusEoA.InfiniteComp.NearIdSeq.continuous_fwdLim_param

-- Round 13 (T6 R2): Factor.lean, FactorTorus.lean (single factor from E4, generic in a UnitFamily since round 17; support, affine core, displacement)
#print axioms TorusEoA.Khat_core
#print axioms TorusEoA.norm_fderiv_fderiv_Khat_le
#print axioms TorusEoA.perLift_eq_resc
#print axioms TorusEoA.factorCM_eq_self
#print axioms TorusEoA.factorCM_affine
#print axioms TorusEoA.factorCM_disp
#print axioms TorusEoA.norm_fderiv_factorCM_sub_id_le

-- Round 13: ReturnsFinal.lean (prop:returns; no common lift a.e.; T5 complete: expansion a.e. given Kingman)
#print axioms TorusEoA.FactorScheme.returnsAt_of_good
#print axioms TorusEoA.FactorScheme.noCommonLift_ae
#print axioms TorusEoA.FactorScheme.expanding_ae
#print axioms TorusEoA.target_of_kingman_of_schemes

-- Round 13 (T6 R2): Colours.lean (colour maps, disjoint supports, slots and rank)
#print axioms TorusEoA.Colours.disjoint_supp
#print axioms TorusEoA.Colours.FactorHyp.nearIdSeq_colourMap
#print axioms TorusEoA.Colours.FactorHyp.nearIdInv_colourMap
#print axioms TorusEoA.Colours.pairwise_rank_slotList
#print axioms TorusEoA.Colours.rank_injective

-- Round 13 (T6 R3): FactorBounds.lean (factor C0/C1/C2 bounds, inverse, equivariance, joint continuity)
#print axioms TorusEoA.norm_factorCM_sub_le
#print axioms TorusEoA.norm_fderiv_factorCM_sub_id_le'
#print axioms TorusEoA.norm_fderiv_fderiv_factorCM_le
#print axioms TorusEoA.lip_fderiv_factorCM_inv
#print axioms TorusEoA.continuous_factorCM
#print axioms TorusEoA.factorCM_toFun_add_lat

-- Round 13 (T6 R3): FactorHypInst.lean (the concrete factors satisfy the colour-map hypotheses)
#print axioms TorusEoA.factorCM_mapsTo
#print axioms TorusEoA.factorHyp_factorCM
#print axioms TorusEoA.nearIdSeq_factorCM
#print axioms TorusEoA.nearIdInv_factorCM

-- Round 13 (T6 R3/R4): Construction.lean, Decomp.lean (the random pair, masks, order, pieces; decomp ingredients)
#print axioms TorusEoA.Construction.Data.sel_frozen
#print axioms TorusEoA.Construction.order_perm
#print axioms TorusEoA.Construction.Data.piece_frozen
#print axioms TorusEoA.Construction.Data.piece_gen
#print axioms TorusEoA.Construction.compList_band_split
#print axioms TorusEoA.Construction.fwd_colourMap_eq
#print axioms TorusEoA.Construction.tendsto_compList_seq

-- Round 13 (T6 R4): Closeness.lean (C2 closeness of the perturbed maps)
#print axioms TorusEoA.ConservativeMap.exists_C2_bound
#print axioms TorusEoA.c2Close_fwdLimCM
#print axioms TorusEoA.exists_eps_c2Close

-- Round 14 (T6 R4): SchemeFields.lean (Countable FactorIndex, measurability, bound, deriv_lip)
#print axioms TorusEoA.Construction.Data.measurable_toFun
#print axioms TorusEoA.Construction.Data.measurable_derT
#print axioms TorusEoA.Construction.Data.measurable_inv_toFun
#print axioms TorusEoA.Construction.Data.measurable_inv_derT
#print axioms TorusEoA.Construction.Data.bound
#print axioms TorusEoA.Construction.Data.deriv_lip

-- Round 14 (T6 R4): DecompProof.lean (decomp; prefix identities for motion and partial_bound)
#print axioms TorusEoA.Construction.Data.decomp
#print axioms TorusEoA.Construction.Data.prefixList_eq_scheme
#print axioms TorusEoA.Construction.Data.sel_toFun_eq_above_comp_prefix
#print axioms TorusEoA.Construction.Data.derT_prefixList
#print axioms TorusEoA.Construction.aboveMask_eq_rank

-- Round 14 (T6): SchemeInstance.lean (the FactorScheme instance, exists_scheme, target modulo motion/partial_bound)
#print axioms TorusEoA.facScheme
#print axioms TorusEoA.exists_scheme
#print axioms TorusEoA.target

-- Round 14 (T6): MotionBound.lean, Final.lean (motion, partial_bound; THE TARGET THEOREM from E2 and E4)
#print axioms TorusEoA.Construction.Data.motion
#print axioms TorusEoA.Construction.Data.factor_disp
#print axioms TorusEoA.Construction.Data.partial_bound
#print axioms TorusEoA.motionHyp_facData
#print axioms TorusEoA.target_final

-- Round 15 (C^r and C^infty): Regularity.lean (statement; openness in every class)
#print axioms TorusEoA.opennessIn

-- Round 15 (C^r): Truncation.lean (finite truncations; C1 convergence; an expanding truncation a.s.; general kappa)
#print axioms TorusEoA.Construction.Data.contDiff_truncCM
#print axioms TorusEoA.Construction.Data.eventually_c1Close_truncPair
#print axioms TorusEoA.Construction.Data.exists_expanding_truncPair
#print axioms TorusEoA.facSchemeOf
#print axioms TorusEoA.exists_eps_truncPair_expanding_ae

-- Round 15 (C^r): CkCompose.lean (uniform C^k bounds for compositions; C^k closeness after a base map)
#print axioms TorusEoA.CkCompose.norm_iteratedFDeriv_fwd_sub_le
#print axioms TorusEoA.CkCompose.norm_iteratedFDeriv_comp_sub_le
#print axioms TorusEoA.CkCompose.ckClose_fwd_comp
#print axioms TorusEoA.ConservativeMap.IsOfClass.exists_Ck_bound

-- Round 15 (C^r): ColourCk.lean (C^k bounds and smoothness of colour maps and their inverses)
#print axioms TorusEoA.Colours.norm_iteratedFDeriv_compList_sub_id_le
#print axioms TorusEoA.Colours.FactorCkHyp.norm_iteratedFDeriv_colourMap_sub_id_le
#print axioms TorusEoA.Colours.FactorCkHyp.norm_iteratedFDeriv_colourInv_sub_id_le
#print axioms TorusEoA.Colours.FactorHyp.toCkInv

-- Round 15 (C^r): FlowSmooth.lean, FactorSmooth.lean, FactorTorusSmooth.lean (E4-infinity; smooth factors with C^k bounds)
#print axioms TorusEoA.FlowSmoothStatement.of_isFlow
#print axioms TorusEoA.contDiff_infty_Khat
#print axioms TorusEoA.norm_iteratedFDeriv_Khat_sub_le
#print axioms TorusEoA.contDiff_infty_factorCM_toFun
#print axioms TorusEoA.contDiff_infty_factorCM_invFun
#print axioms TorusEoA.norm_iteratedFDeriv_factorCM_sub_le
#print axioms TorusEoA.norm_iteratedFDeriv_factorCM_invFun_sub_le

-- Round 15 (C^r): FinalCr.lean (THE TARGET THEOREM IN EVERY CLASS C^r, 2 <= r <= infinity)
#print axioms TorusEoA.isOfClass_truncCM
#print axioms TorusEoA.ckClose_truncCM
#print axioms TorusEoA.densityIn_of
#print axioms TorusEoA.smoothFactorFacts_of
#print axioms TorusEoA.target_all_classes

-- Round 15 (C^r): RegularityConsistency.lean (the C^2 instance of the general statement is the earlier statement)
#print axioms TorusEoA.ckClose_two_iff
#print axioms TorusEoA.targetStatementIn_two_iff

-- Round 16: Birkhoff.lean (pointwise ergodic theorem for bounded functions, from the maximal ergodic theorem)
#print axioms TorusEoA.Birkhoff.setIntegral_nonneg_of_invariant
#print axioms TorusEoA.birkhoffBounded

-- Round 16: Kingman.lean, KingmanFinal.lean (Kingman proved; E2 removed)
#print axioms TorusEoA.KingmanProof.block_bound
#print axioms TorusEoA.kingman_of_birkhoff
#print axioms TorusEoA.kingman
#print axioms TorusEoA.target_C2
#print axioms TorusEoA.target_Cr

-- Round 17: UnitFamily.lean, FlowFamily.lean (the construction is generic in a unit-scale family;
-- the flow assumptions E4, E4∞ enter only through the instance flowFamily)
#print axioms TorusEoA.UnitFamily.bound_spec
#print axioms TorusEoA.UnitFamily.norm_fderiv_fderiv_K_le
#print axioms TorusEoA.UnitFamily.norm_fderiv_fderiv_Kinv_le
#print axioms TorusEoA.FactorSmallC.toFactorSmall
#print axioms TorusEoA.c_mul_ampD_le_tenth
#print axioms TorusEoA.target_C2_of
#print axioms TorusEoA.target_Cr_of
#print axioms TorusEoA.flowFamily

-- Round 17: GenFactor*.lean, Unconditional.lean (generating-function factors; NO HYPOTHESES)
#print axioms TorusEoA.GenFactor.det_fderiv_genK
#print axioms TorusEoA.GenFactor.genK_core
#print axioms TorusEoA.GenFactor.genK_bound
#print axioms TorusEoA.genFamily
#print axioms TorusEoA.targetStatement
#print axioms TorusEoA.targetStatementAllClasses
