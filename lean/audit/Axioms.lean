import DiameterSix

/-! Public constants grouped by defining module. See `Inventory.lean` for the kernel inventory. -/

-- DiameterSix.Assembly
#print axioms DiameterSix.Assembly.Levels
#print axioms DiameterSix.Assembly.Levels.branch
#print axioms DiameterSix.Assembly.Levels.casesOn
#print axioms DiameterSix.Assembly.Levels.graph
#print axioms DiameterSix.Assembly.Levels.isoOfBijections
#print axioms DiameterSix.Assembly.Levels.isoOfSignature
#print axioms DiameterSix.Assembly.Levels.mk
#print axioms DiameterSix.Assembly.Levels.mk.inj
#print axioms DiameterSix.Assembly.Levels.mk.injEq
#print axioms DiameterSix.Assembly.Levels.mk.sizeOf_spec
#print axioms DiameterSix.Assembly.Levels.noConfusion
#print axioms DiameterSix.Assembly.Levels.noConfusionType
#print axioms DiameterSix.Assembly.Levels.parent
#print axioms DiameterSix.Assembly.Levels.parent.eq_1
#print axioms DiameterSix.Assembly.Levels.parent.eq_2
#print axioms DiameterSix.Assembly.Levels.parent.eq_3
#print axioms DiameterSix.Assembly.Levels.parent.eq_4
#print axioms DiameterSix.Assembly.Levels.parent.match_1
#print axioms DiameterSix.Assembly.Levels.parent₂
#print axioms DiameterSix.Assembly.Levels.parent₃
#print axioms DiameterSix.Assembly.Levels.rec
#print axioms DiameterSix.Assembly.Levels.recOn
#print axioms DiameterSix.Assembly.Levels.signature
#print axioms DiameterSix.Assembly.Levels.terminalCount
#print axioms DiameterSix.Assembly.Parameters
#print axioms DiameterSix.Assembly.Parameters.casesOn
#print axioms DiameterSix.Assembly.Parameters.clusters
#print axioms DiameterSix.Assembly.Parameters.directLeaves
#print axioms DiameterSix.Assembly.Parameters.mk
#print axioms DiameterSix.Assembly.Parameters.mk.inj
#print axioms DiameterSix.Assembly.Parameters.mk.injEq
#print axioms DiameterSix.Assembly.Parameters.mk.sizeOf_spec
#print axioms DiameterSix.Assembly.Parameters.noConfusion
#print axioms DiameterSix.Assembly.Parameters.noConfusionType
#print axioms DiameterSix.Assembly.Parameters.rec
#print axioms DiameterSix.Assembly.Parameters.recOn
#print axioms DiameterSix.Assembly.Parameters.signature
#print axioms DiameterSix.Assembly.Parameters.wings
#print axioms DiameterSix.Assembly.Shell
#print axioms DiameterSix.Assembly.Vertices
#print axioms DiameterSix.Assembly.WingParameters
#print axioms DiameterSix.Assembly.WingParameters.casesOn
#print axioms DiameterSix.Assembly.WingParameters.clusters
#print axioms DiameterSix.Assembly.WingParameters.directLeaves
#print axioms DiameterSix.Assembly.WingParameters.mk
#print axioms DiameterSix.Assembly.WingParameters.mk.inj
#print axioms DiameterSix.Assembly.WingParameters.mk.injEq
#print axioms DiameterSix.Assembly.WingParameters.mk.sizeOf_spec
#print axioms DiameterSix.Assembly.WingParameters.noConfusion
#print axioms DiameterSix.Assembly.WingParameters.noConfusionType
#print axioms DiameterSix.Assembly.WingParameters.rec
#print axioms DiameterSix.Assembly.WingParameters.recOn
#print axioms DiameterSix.Assembly.diameterSixCentre
#print axioms DiameterSix.Assembly.isoOfParameters
#print axioms DiameterSix.Assembly.levelsOfTree
#print axioms DiameterSix.Assembly.spanningTree_eq
#print axioms DiameterSix.Assembly.treeLevelIso
#print axioms DiameterSix.Assembly.treesIsoOfParameters
#print axioms SimpleGraph.Walk.drop.eq_1
#print axioms SimpleGraph.Walk.drop.eq_2
#print axioms SimpleGraph.Walk.drop.eq_3
#print axioms SimpleGraph.Walk.take.eq_1
#print axioms SimpleGraph.Walk.take.eq_2
#print axioms SimpleGraph.Walk.take.eq_3

-- DiameterSix.BareComparison
#print axioms DiameterSix.BareComparison.centralPool
#print axioms DiameterSix.BareComparison.centralPool.eq_1
#print axioms DiameterSix.BareComparison.deepPools
#print axioms DiameterSix.BareComparison.deepPools.eq_1
#print axioms DiameterSix.BareComparison.recover_remaining_on_levels

-- DiameterSix.BareNeighbours
#print axioms DiameterSix.BareNeighbours.adjacent_orientation
#print axioms DiameterSix.BareNeighbours.neighbour_sum_of_oneRed
#print axioms DiameterSix.BareNeighbours.oneRed
#print axioms DiameterSix.BareNeighbours.oneRed.eq_1
#print axioms DiameterSix.BareNeighbours.oneRed_expansion
#print axioms DiameterSix.BareNeighbours.pairRed
#print axioms DiameterSix.BareNeighbours.pairRed.eq_1
#print axioms DiameterSix.BareNeighbours.pairRed_expansion

-- DiameterSix.BareWings
#print axioms DiameterSix.BareWings.clusterLog
#print axioms DiameterSix.BareWings.clusterLog.eq_1
#print axioms DiameterSix.BareWings.clusterPoly
#print axioms DiameterSix.BareWings.clusterPoly.eq_1
#print axioms DiameterSix.BareWings.const_primitive
#print axioms DiameterSix.BareWings.derivative_negativeExp
#print axioms DiameterSix.BareWings.derivative_primitive
#print axioms DiameterSix.BareWings.exp_log
#print axioms DiameterSix.BareWings.exp_log_product
#print axioms DiameterSix.BareWings.poolLog
#print axioms DiameterSix.BareWings.poolLog.eq_1
#print axioms DiameterSix.BareWings.poolLog_constant
#print axioms DiameterSix.BareWings.poolLog_eq
#print axioms DiameterSix.BareWings.poolLog_injective
#print axioms DiameterSix.BareWings.poolPoly
#print axioms DiameterSix.BareWings.poolPoly.eq_1
#print axioms DiameterSix.BareWings.poolPoly_cons
#print axioms DiameterSix.BareWings.poolPoly_injective
#print axioms DiameterSix.BareWings.pool_constant
#print axioms DiameterSix.BareWings.pool_negativeExp
#print axioms DiameterSix.BareWings.pool_roots
#print axioms DiameterSix.BareWings.primitive
#print axioms DiameterSix.BareWings.primitive.eq_1
#print axioms DiameterSix.BareWings.primitive.match_1
#print axioms DiameterSix.BareWings.recover_bare_and_center
#print axioms DiameterSix.BareWings.recover_bare_pools
#print axioms DiameterSix.BareWings.starMoment
#print axioms DiameterSix.BareWings.starMoment.eq_1
#print axioms DiameterSix.BareWings.steinerWingProduct
#print axioms DiameterSix.BareWings.totalWingProduct
#print axioms DiameterSix.BareWings.totalWingProduct.eq_1
#print axioms DiameterSix.BareWings.unitLog
#print axioms DiameterSix.BareWings.unitLog.eq_1
#print axioms DiameterSix.BareWings.unitLog_injective
#print axioms DiameterSix.BareWings.unitLog_mul
#print axioms DiameterSix.Series.negativeExp.eq_1

-- DiameterSix.Centre
#print axioms DiameterSix.Centre.PS
#print axioms DiameterSix.Centre.Wing
#print axioms DiameterSix.Centre.blueFactor
#print axioms DiameterSix.Centre.blueFactor.eq_1
#print axioms DiameterSix.Centre.blue_at_max
#print axioms DiameterSix.Centre.centreObservable
#print axioms DiameterSix.Centre.centreObservable.eq_1
#print axioms DiameterSix.Centre.centre_type_of_mass
#print axioms DiameterSix.Centre.even_specialization_type
#print axioms DiameterSix.Centre.gamma_at_root
#print axioms DiameterSix.Centre.leafyProduct
#print axioms DiameterSix.Centre.leafyProduct.eq_1
#print axioms DiameterSix.Centre.poolValue
#print axioms DiameterSix.Centre.poolValue.eq_1
#print axioms DiameterSix.Centre.poolValue_injective
#print axioms DiameterSix.Centre.pools
#print axioms DiameterSix.Centre.pools.eq_1
#print axioms DiameterSix.Centre.recover_centre
#print axioms DiameterSix.Centre.recover_from_wing_products
#print axioms DiameterSix.Centre.redFactor
#print axioms DiameterSix.Centre.redFactor.eq_1
#print axioms DiameterSix.Centre.red_at_all
#print axioms DiameterSix.Centre.red_factor_positive
#print axioms DiameterSix.Centre.rootTypes
#print axioms DiameterSix.Centre.rootTypes.eq_1
#print axioms DiameterSix.Centre.rootX
#print axioms DiameterSix.Centre.rootX.eq_1
#print axioms DiameterSix.Centre.rootX_gt
#print axioms DiameterSix.Centre.rootX_val
#print axioms DiameterSix.Centre.shiftedTerminal
#print axioms DiameterSix.Centre.shiftedTerminal.eq_1
#print axioms DiameterSix.Centre.terminalProduct
#print axioms DiameterSix.Centre.terminalProduct.eq_1
#print axioms DiameterSix.Centre.terminalProduct_one
#print axioms DiameterSix.Centre.terminalProduct_zero
#print axioms DiameterSix.Centre.thirdActivity
#print axioms DiameterSix.Centre.thirdActivity.eq_1
#print axioms DiameterSix.Centre.two_coefficients

-- DiameterSix.ColorSeparation
#print axioms DiameterSix.Graph.OrdinaryCSFEq
#print axioms DiameterSix.Graph.csfInPowerSums_eq_of_ordinaryCSFEq
#print axioms DiameterSix.Graph.diam_eq_of_ordinaryCSFEq
#print axioms DiameterSix.Graph.ordinaryCSFEq_iff_csfInPowerSums_eq
#print axioms DiameterSix.Graph.powerSums_separate
#print axioms DiameterSix.Graph.signedPowerCoeff_eq_of_ordinaryCSFEq
#print axioms DiameterSix.Graph.steinerCount_eq_of_ordinaryCSFEq

-- DiameterSix.CoreStarCuts
#print axioms DiameterSix.CoreStarCuts.blocks
#print axioms DiameterSix.CoreStarCuts.blocks.eq_1
#print axioms DiameterSix.CoreStarCuts.coreSum
#print axioms DiameterSix.CoreStarCuts.coreSum.eq_1
#print axioms DiameterSix.CoreStarCuts.ordinaryAtStars
#print axioms DiameterSix.CoreStarCuts.ordinaryAtStars.eq_1
#print axioms DiameterSix.CoreStarCuts.ordinaryAtStars_attach
#print axioms DiameterSix.CoreStarCuts.ordinaryAtStars_pruned
#print axioms DiameterSix.CoreStarCuts.pruned_starPolynomial_eq_of_ordinaryCSFEq
#print axioms DiameterSix.CoreStarCuts.spin_eq_coreSum
#print axioms DiameterSix.CoreStarCuts.starBlock
#print axioms DiameterSix.CoreStarCuts.starBlock.eq_1
#print axioms DiameterSix.CoreStarCuts.starPolynomial_pruned

-- DiameterSix.CoreStarDegree
#print axioms DiameterSix.CoreStarDegree.all_bare_edges_at_centre
#print axioms DiameterSix.CoreStarDegree.attain_no_bare_edge
#print axioms DiameterSix.CoreStarDegree.attain_with_bare_edge
#print axioms DiameterSix.CoreStarDegree.block
#print axioms DiameterSix.CoreStarDegree.cut_from_representatives
#print axioms DiameterSix.CoreStarDegree.marked
#print axioms DiameterSix.CoreStarDegree.marked.eq_1
#print axioms DiameterSix.CoreStarDegree.mass
#print axioms DiameterSix.CoreStarDegree.no_bare_edge
#print axioms DiameterSix.CoreStarDegree.within

-- DiameterSix.CoreTypesGraph
#print axioms DiameterSix.CoreTypesGraph.degreeLeaves
#print axioms DiameterSix.CoreTypesGraph.degreeLeaves_of_ordinaryCSFEq
#print axioms DiameterSix.CoreTypesGraph.jointTypes
#print axioms DiameterSix.CoreTypesGraph.jointTypes_of_ordinaryCSFEq
#print axioms DiameterSix.CoreTypesGraph.leafCount
#print axioms DiameterSix.CoreTypesGraph.leafCount.eq_1
#print axioms DiameterSix.CoreTypesGraph.normalized
#print axioms DiameterSix.CoreTypesGraph.normalized.eq_1
#print axioms DiameterSix.CoreTypesGraph.normalized_zero
#print axioms DiameterSix.CoreTypesGraph.spin_normalization

-- DiameterSix.ExtremalMarkings
#print axioms DiameterSix.BareWings.steinerWingProduct.eq_1
#print axioms DiameterSix.ExtremalMarkings.Choice
#print axioms DiameterSix.ExtremalMarkings.Marking
#print axioms DiameterSix.ExtremalMarkings.PoolChoice
#print axioms DiameterSix.ExtremalMarkings.admissible
#print axioms DiameterSix.ExtremalMarkings.chosen
#print axioms DiameterSix.ExtremalMarkings.chosen.eq_1
#print axioms DiameterSix.ExtremalMarkings.chosen.eq_2
#print axioms DiameterSix.ExtremalMarkings.chosen.match_1
#print axioms DiameterSix.ExtremalMarkings.emptyChoice
#print axioms DiameterSix.ExtremalMarkings.emptyChoice.eq_1
#print axioms DiameterSix.ExtremalMarkings.extremal_coefficient
#print axioms DiameterSix.ExtremalMarkings.extremal_enumerator
#print axioms DiameterSix.ExtremalMarkings.markCount
#print axioms DiameterSix.ExtremalMarkings.markCount.eq_1
#print axioms DiameterSix.ExtremalMarkings.poolCount
#print axioms DiameterSix.ExtremalMarkings.poolCount.eq_1
#print axioms DiameterSix.ExtremalMarkings.recover_from_indexed_counts

-- DiameterSix.Factorization
#print axioms DiameterSix.Factorization.WingData
#print axioms DiameterSix.Factorization.WingData.casesOn
#print axioms DiameterSix.Factorization.WingData.clusterOrders
#print axioms DiameterSix.Factorization.WingData.factor
#print axioms DiameterSix.Factorization.WingData.factor.eq_1
#print axioms DiameterSix.Factorization.WingData.factor_irreducible
#print axioms DiameterSix.Factorization.WingData.mk
#print axioms DiameterSix.Factorization.WingData.mk.inj
#print axioms DiameterSix.Factorization.WingData.mk.injEq
#print axioms DiameterSix.Factorization.WingData.mk.sizeOf_spec
#print axioms DiameterSix.Factorization.WingData.noConfusion
#print axioms DiameterSix.Factorization.WingData.noConfusionType
#print axioms DiameterSix.Factorization.WingData.nonempty
#print axioms DiameterSix.Factorization.WingData.rec
#print axioms DiameterSix.Factorization.WingData.recOn
#print axioms DiameterSix.Factorization.WingData.weight
#print axioms DiameterSix.Factorization.exponentSum_injective
#print axioms DiameterSix.Factorization.leafyWingProduct_injective
#print axioms DiameterSix.Factorization.poolPolynomial
#print axioms DiameterSix.Factorization.poolPolynomial.eq_1
#print axioms DiameterSix.Factorization.pool_first
#print axioms DiameterSix.Factorization.pool_zero
#print axioms DiameterSix.Factorization.wing
#print axioms DiameterSix.Factorization.wing.eq_1
#print axioms DiameterSix.Factorization.wing_coeff_k
#print axioms DiameterSix.Factorization.wing_degree
#print axioms DiameterSix.Factorization.wing_irreducible

-- DiameterSix.Graph
#print axioms DiameterSix.Graph.choose_transform_injective
#print axioms DiameterSix.Graph.chromaticEval
#print axioms DiameterSix.Graph.chromaticEval.eq_1
#print axioms DiameterSix.Graph.chromaticEval_eq_eval_csfInPowerSums
#print axioms DiameterSix.Graph.chromaticEval_power_sums
#print axioms DiameterSix.Graph.chromaticEval_signedPowerCoeff
#print axioms DiameterSix.Graph.coeff_csfInPowerSums
#print axioms DiameterSix.Graph.componentSizes
#print axioms DiameterSix.Graph.componentSizes.eq_1
#print axioms DiameterSix.Graph.componentSizes_card_delete
#print axioms DiameterSix.Graph.componentSizes_square_sum
#print axioms DiameterSix.Graph.component_edge_card_add_one
#print axioms DiameterSix.Graph.component_power_sums
#print axioms DiameterSix.Graph.count_connected_cuts
#print axioms DiameterSix.Graph.csfInPowerSums
#print axioms DiameterSix.Graph.csfInPowerSums.eq_1
#print axioms DiameterSix.Graph.cutPartitions
#print axioms DiameterSix.Graph.cutPartitions.eq_1
#print axioms DiameterSix.Graph.cutPartitions_eq_of_signedPowerCoeff_eq
#print axioms DiameterSix.Graph.cutShapes
#print axioms DiameterSix.Graph.cutShapes.eq_1
#print axioms DiameterSix.Graph.cutShapes_eq_of_signedPowerCoeff_eq
#print axioms DiameterSix.Graph.cut_pair_moment
#print axioms DiameterSix.Graph.delete_complement_eq_retained
#print axioms DiameterSix.Graph.diam_eq_of_csfInPowerSums_eq
#print axioms DiameterSix.Graph.diam_eq_of_cutPartitions_eq
#print axioms DiameterSix.Graph.diam_eq_of_signedPowerCoeff_eq
#print axioms DiameterSix.Graph.distanceCount
#print axioms DiameterSix.Graph.distanceCount.eq_1
#print axioms DiameterSix.Graph.distanceCount_eq_of_cutPartitions_eq
#print axioms DiameterSix.Graph.distanceCount_eq_of_signedPowerCoeff_eq
#print axioms DiameterSix.Graph.forest_edge_component_card
#print axioms DiameterSix.Graph.order_eq_of_signedPowerCoeff_eq
#print axioms DiameterSix.Graph.reachable_delete_iff_avoids
#print axioms DiameterSix.Graph.signedPowerCoeff
#print axioms DiameterSix.Graph.signedPowerCoeff.eq_1
#print axioms DiameterSix.Graph.sum_component_colorings

-- DiameterSix.LeafyTop
#print axioms DiameterSix.LeafyTop.centerBlock
#print axioms DiameterSix.LeafyTop.centerBlock.eq_1
#print axioms DiameterSix.LeafyTop.centerBlock_binomial
#print axioms DiameterSix.LeafyTop.classified
#print axioms DiameterSix.LeafyTop.classified.eq_1
#print axioms DiameterSix.LeafyTop.classified_eq_layer
#print axioms DiameterSix.LeafyTop.pools_from_layer
#print axioms DiameterSix.LeafyTop.recovery_from_classified
#print axioms DiameterSix.LeafyTop.weight_and_pools
#print axioms DiameterSix.StarLayer.newtonForm.eq_1

-- DiameterSix.LevelsMarkings
#print axioms DiameterSix.Graph.steinerEdges.eq_1
#print axioms DiameterSix.LevelsMarkings.At
#print axioms DiameterSix.LevelsMarkings.Cluster
#print axioms DiameterSix.LevelsMarkings.DeepWing
#print axioms DiameterSix.LevelsMarkings.Leaf
#print axioms DiameterSix.LevelsMarkings.Section
#print axioms DiameterSix.LevelsMarkings.Site
#print axioms DiameterSix.LevelsMarkings.centerSteinerData
#print axioms DiameterSix.LevelsMarkings.centerSteinerData_eq_of_ordinaryCSFEq
#print axioms DiameterSix.LevelsMarkings.choices
#print axioms DiameterSix.LevelsMarkings.choices.eq_1
#print axioms DiameterSix.LevelsMarkings.clusterParameter
#print axioms DiameterSix.LevelsMarkings.deep_card_eq_of_ordinaryCSFEq
#print axioms DiameterSix.LevelsMarkings.deep_isGreatest
#print axioms DiameterSix.LevelsMarkings.indexEquiv
#print axioms DiameterSix.LevelsMarkings.instDecidableEqVertices
#print axioms DiameterSix.LevelsMarkings.markingEquiv
#print axioms DiameterSix.LevelsMarkings.product_eq_of_ordinaryCSFEq
#print axioms DiameterSix.LevelsMarkings.site
#print axioms DiameterSix.LevelsMarkings.site.eq_1
#print axioms DiameterSix.LevelsMarkings.site.match_1
#print axioms DiameterSix.LevelsMarkings.siteCount
#print axioms DiameterSix.LevelsMarkings.steinerExcess
#print axioms DiameterSix.LevelsMarkings.steiner_coefficient
#print axioms DiameterSix.LevelsMarkings.vertices
#print axioms DiameterSix.LevelsMarkings.vertices.eq_1
#print axioms DiameterSix.LevelsSteiner.usedDeep.eq_1

-- DiameterSix.LevelsSteiner
#print axioms DiameterSix.LevelsSteiner.Tag
#print axioms DiameterSix.LevelsSteiner.bound_and_extremal_positions
#print axioms DiameterSix.LevelsSteiner.childEdge
#print axioms DiameterSix.LevelsSteiner.childEdge.eq_1
#print axioms DiameterSix.LevelsSteiner.childEdge.eq_2
#print axioms DiameterSix.LevelsSteiner.childEdge.eq_3
#print axioms DiameterSix.LevelsSteiner.childEdge.match_1
#print axioms DiameterSix.LevelsSteiner.childEdge_injective
#print axioms DiameterSix.LevelsSteiner.clusterKey
#print axioms DiameterSix.LevelsSteiner.clusterKey.eq_1
#print axioms DiameterSix.LevelsSteiner.clusterKey.eq_2
#print axioms DiameterSix.LevelsSteiner.clusterKey.eq_3
#print axioms DiameterSix.LevelsSteiner.deep
#print axioms DiameterSix.LevelsSteiner.diameter_six_extremal
#print axioms DiameterSix.LevelsSteiner.eligible
#print axioms DiameterSix.LevelsSteiner.eligible.eq_1
#print axioms DiameterSix.LevelsSteiner.eligible.eq_2
#print axioms DiameterSix.LevelsSteiner.eligible.eq_3
#print axioms DiameterSix.LevelsSteiner.eligible.match_1
#print axioms DiameterSix.LevelsSteiner.extremal_histogram
#print axioms DiameterSix.LevelsSteiner.extremal_iff
#print axioms DiameterSix.LevelsSteiner.instDecidableEqVertices
#print axioms DiameterSix.LevelsSteiner.levels_is_tree
#print axioms DiameterSix.LevelsSteiner.pathTags
#print axioms DiameterSix.LevelsSteiner.pathTags.eq_1
#print axioms DiameterSix.LevelsSteiner.pathTags.eq_2
#print axioms DiameterSix.LevelsSteiner.pathTags.eq_3
#print axioms DiameterSix.LevelsSteiner.pathTags.eq_4
#print axioms DiameterSix.LevelsSteiner.pathTags.match_1
#print axioms DiameterSix.LevelsSteiner.residual
#print axioms DiameterSix.LevelsSteiner.residual.eq_1
#print axioms DiameterSix.LevelsSteiner.residual.eq_2
#print axioms DiameterSix.LevelsSteiner.residual.eq_3
#print axioms DiameterSix.LevelsSteiner.residual.eq_4
#print axioms DiameterSix.LevelsSteiner.residual_size
#print axioms DiameterSix.LevelsSteiner.rootPath
#print axioms DiameterSix.LevelsSteiner.rootPath.eq_1
#print axioms DiameterSix.LevelsSteiner.rootPath.eq_2
#print axioms DiameterSix.LevelsSteiner.rootPath.eq_3
#print axioms DiameterSix.LevelsSteiner.rootPath.eq_4
#print axioms DiameterSix.LevelsSteiner.rootPath.match_1
#print axioms DiameterSix.LevelsSteiner.rootPath_edges
#print axioms DiameterSix.LevelsSteiner.rootPath_simple
#print axioms DiameterSix.LevelsSteiner.two_deep_of_diameter_six
#print axioms DiameterSix.LevelsSteiner.usedDeep

-- DiameterSix.ManyBareWeights
#print axioms DiameterSix.ManyBareWeights.R
#print axioms DiameterSix.ManyBareWeights.layer
#print axioms DiameterSix.ManyBareWeights.many_bare_centre_weight
#print axioms DiameterSix.ManyBareWeights.perturbed_products_ne

-- DiameterSix.Paths
#print axioms DiameterSix.Paths.iso_of_csf_eq_of_path
#print axioms DiameterSix.Paths.path_of_order_diam
#print axioms DiameterSix.Paths.path_of_ordinaryCSF
#print axioms DiameterSix.Paths.path_order_diam
#print axioms DiameterSix.Paths.path_reconstruction
#print axioms DiameterSix.Paths.sevenVertexDiameterSix
#print axioms DiameterSix.Paths.sevenVertex_of_ordinaryCSF

-- DiameterSix.Polynomial
#print axioms DiameterSix.clusterProfile
#print axioms DiameterSix.clusterProfile.eq_1
#print axioms DiameterSix.clusterProfile_injective
#print axioms DiameterSix.clusterRatioFirst
#print axioms DiameterSix.firstProductLayer
#print axioms DiameterSix.recoverAtLeafySlope
#print axioms DiameterSix.recoverWingPools
#print axioms DiameterSix.recoverWingProfiles
#print axioms DiameterSix.resonantWingFirst
#print axioms DiameterSix.slope_source_iff
#print axioms DiameterSix.twoColourOperator
#print axioms DiameterSix.twoColourOperator.eq_1
#print axioms DiameterSix.twoColourOperator_injective
#print axioms DiameterSix.twoColourTaylorLayer
#print axioms DiameterSix.twoColourWings_injective
#print axioms DiameterSix.wingPolynomial
#print axioms DiameterSix.wingPolynomial.eq_1
#print axioms DiameterSix.wingPoolSignature
#print axioms DiameterSix.wingPoolSignature.eq_1
#print axioms DiameterSix.wingPoolSignature_injective
#print axioms DiameterSix.wingRatioFirst
#print axioms DiameterSix.wingRoot_injective

-- DiameterSix.Proper
#print axioms DiameterSix.Proper.Data
#print axioms DiameterSix.Proper.Data.casesOn
#print axioms DiameterSix.Proper.Data.centerDegree
#print axioms DiameterSix.Proper.Data.centerPool
#print axioms DiameterSix.Proper.Data.centerWeight
#print axioms DiameterSix.Proper.Data.hubs
#print axioms DiameterSix.Proper.Data.hubs.eq_1
#print axioms DiameterSix.Proper.Data.independent
#print axioms DiameterSix.Proper.Data.independent.eq_1
#print axioms DiameterSix.Proper.Data.many
#print axioms DiameterSix.Proper.Data.mk
#print axioms DiameterSix.Proper.Data.mk.inj
#print axioms DiameterSix.Proper.Data.mk.injEq
#print axioms DiameterSix.Proper.Data.mk.sizeOf_spec
#print axioms DiameterSix.Proper.Data.noConfusion
#print axioms DiameterSix.Proper.Data.noConfusionType
#print axioms DiameterSix.Proper.Data.rec
#print axioms DiameterSix.Proper.Data.recOn
#print axioms DiameterSix.Proper.Data.totalPool
#print axioms DiameterSix.Proper.Data.totalPool.eq_1
#print axioms DiameterSix.Proper.Data.wingPool
#print axioms DiameterSix.Proper.Data.wings
#print axioms DiameterSix.Proper.K
#print axioms DiameterSix.Proper.centralExcess_from_edges
#print axioms DiameterSix.Proper.recoverProper
#print axioms DiameterSix.Proper.wingDegreeSum
#print axioms DiameterSix.Proper.wingDegreeSum.eq_1
#print axioms DiameterSix.Proper.wingWeightSum
#print axioms DiameterSix.Proper.wingWeightSum.eq_1

-- DiameterSix.ProperLeaves
#print axioms DiameterSix.ProperSpin.shell_allLeafy_iff
#print axioms DiameterSix.ProperSpin.tree_allLeafy_iff

-- DiameterSix.ProperObservations
#print axioms DiameterSix.Proper.Data.centerDegree.eq_1
#print axioms DiameterSix.Proper.Data.independentAt
#print axioms DiameterSix.Proper.Data.independentAt.eq_1
#print axioms DiameterSix.Proper.Data.independentPolynomial
#print axioms DiameterSix.Proper.Data.independentPolynomial.eq_1
#print axioms DiameterSix.Proper.Data.types
#print axioms DiameterSix.Proper.Data.types.eq_1
#print axioms DiameterSix.Proper.Data.wingPool.eq_1
#print axioms DiameterSix.Proper.independentPolynomial_injective
#print axioms DiameterSix.Proper.map_independentAt
#print axioms DiameterSix.Proper.types_of_independentPolynomial

-- DiameterSix.ProperRecognition
#print axioms DiameterSix.Graph.AllLeafy
#print axioms DiameterSix.Graph.allLeafy_iff_cut_witness
#print axioms DiameterSix.Graph.allLeafy_iff_iso
#print axioms DiameterSix.Graph.allLeafy_iff_of_diameterSix
#print axioms DiameterSix.Graph.allLeafy_iff_of_ordinaryCSFEq
#print axioms DiameterSix.Graph.forcedEdges
#print axioms DiameterSix.Graph.forcedEdges.eq_1
#print axioms DiameterSix.Graph.forced_card_eq_single_cut_count
#print axioms DiameterSix.Graph.leaf_and_core_cards_of_ordinaryCSFEq
#print axioms DiameterSix.Graph.one_mem_componentSizes_iff
#print axioms DiameterSix.Graph.originalLeaf_card_eq_forced
#print axioms DiameterSix.Graph.originalLeaf_iff_iso

-- DiameterSix.ProperReconstruction
#print axioms DiameterSix.ProperSpin.proper_against_arbitrary

-- DiameterSix.ProperSpin
#print axioms DiameterSix.Assembly.Levels.signature.eq_1
#print axioms DiameterSix.Assembly.Levels.terminalCount.eq_1
#print axioms DiameterSix.Graph.absorbedActivity.eq_1
#print axioms DiameterSix.LevelsSteiner.deep.eq_1
#print axioms DiameterSix.ProperSpin.Point
#print axioms DiameterSix.ProperSpin.Point.D
#print axioms DiameterSix.ProperSpin.Point.casesOn
#print axioms DiameterSix.ProperSpin.Point.increment
#print axioms DiameterSix.ProperSpin.Point.mk
#print axioms DiameterSix.ProperSpin.Point.mk.inj
#print axioms DiameterSix.ProperSpin.Point.mk.injEq
#print axioms DiameterSix.ProperSpin.Point.mk.sizeOf_spec
#print axioms DiameterSix.ProperSpin.Point.noConfusion
#print axioms DiameterSix.ProperSpin.Point.noConfusionType
#print axioms DiameterSix.ProperSpin.Point.rec
#print axioms DiameterSix.ProperSpin.Point.recOn
#print axioms DiameterSix.ProperSpin.Point.t
#print axioms DiameterSix.ProperSpin.Point.third
#print axioms DiameterSix.ProperSpin.Point.x
#print axioms DiameterSix.ProperSpin.Point.y
#print axioms DiameterSix.ProperSpin.allLeafy
#print axioms DiameterSix.ProperSpin.centre
#print axioms DiameterSix.ProperSpin.centre_bound
#print axioms DiameterSix.ProperSpin.coreSize
#print axioms DiameterSix.ProperSpin.coreSize.eq_1
#print axioms DiameterSix.ProperSpin.deepCount_eq
#print axioms DiameterSix.ProperSpin.deep_bound
#print axioms DiameterSix.ProperSpin.independentPolynomial_of_ordinaryCSFEq
#print axioms DiameterSix.ProperSpin.proper_diameterSix
#print axioms DiameterSix.ProperSpin.treeData
#print axioms DiameterSix.ProperSpin.treeIso_of_ordinaryCSFEq

-- DiameterSix.ProperTrees
#print axioms DiameterSix.Proper.Data.shellSignature
#print axioms DiameterSix.Proper.Data.shellSignature.eq_1
#print axioms DiameterSix.Proper.deepCount
#print axioms DiameterSix.Proper.deepCount.eq_1
#print axioms DiameterSix.Proper.deepCount_eq_filter
#print axioms DiameterSix.Proper.leafy_signature_iff
#print axioms DiameterSix.Proper.ofShellSignature
#print axioms DiameterSix.Proper.ofShellSignature.eq_1
#print axioms DiameterSix.Proper.shellSignature_eq_of_independentPolynomial
#print axioms DiameterSix.Proper.shellSignature_ofShellSignature
#print axioms DiameterSix.Proper.treeIsoOfIndependentPolynomial
#print axioms DiameterSix.Proper.wingBranch
#print axioms DiameterSix.Proper.wingBranch.eq_1

-- DiameterSix.Reconstruction.BareReconstruction
#print axioms DiameterSix.BareHubs
#print axioms DiameterSix.bareHubs_iff_levels
#print axioms DiameterSix.bare_against_arbitrary
#print axioms DiameterSix.bare_centralSignature_eq
#print axioms DiameterSix.bare_signature_on_levels
#print axioms DiameterSix.card_gt_two_of_diameterSix
#print axioms DiameterSix.centreLevels
#print axioms DiameterSix.levelsIso
#print axioms DiameterSix.levels_diameter
#print axioms DiameterSix.pruned_top_at_centre

-- DiameterSix.Reconstruction.BareSlope
#print axioms DiameterSix.Slope.leafyWings_of_bare_excess

-- DiameterSix.Reconstruction.BareTop
#print axioms DiameterSix.allClusters
#print axioms DiameterSix.allClusters.eq_1
#print axioms DiameterSix.common_slot_product_ne_zero
#print axioms DiameterSix.pruned_top_of_levels

-- DiameterSix.Reconstruction.Cuts
#print axioms DiameterSix.Cuts.blocks_single_cut
#print axioms DiameterSix.Cuts.coreSum_groups
#print axioms DiameterSix.Cuts.coreSum_groups_with_direct
#print axioms DiameterSix.Cuts.directAt.eq_1
#print axioms DiameterSix.Cuts.localSet
#print axioms DiameterSix.Cuts.localSet.eq_1
#print axioms DiameterSix.Cuts.sections

-- DiameterSix.Reconstruction.CutsAllExcess
#print axioms DiameterSix.Cuts.bareExcess_of_csf

-- DiameterSix.Reconstruction.CutsBijection
#print axioms DiameterSix.Cuts.topCutEquiv

-- DiameterSix.Reconstruction.CutsClassification
#print axioms DiameterSix.Cuts.cut_reaches_top_iff

-- DiameterSix.Reconstruction.CutsCompare
#print axioms DiameterSix.Cuts.bareIndexEquiv
#print axioms DiameterSix.Cuts.classified_bare_of_csf
#print axioms DiameterSix.Cuts.classified_leafy_of_csf
#print axioms DiameterSix.Cuts.geometricBareEquiv
#print axioms DiameterSix.Cuts.hubLeaves.eq_1
#print axioms DiameterSix.Cuts.hub_zero_iff
#print axioms DiameterSix.Cuts.leafy_pools_known_weight
#print axioms DiameterSix.Cuts.leafy_pools_of_numbered
#print axioms DiameterSix.Cuts.numbered_pools
#print axioms DiameterSix.Cuts.observedDigits_eq
#print axioms DiameterSix.Cuts.sitePool_pos

-- DiameterSix.Reconstruction.CutsEdges
#print axioms DiameterSix.Cuts.Forest
#print axioms DiameterSix.Cuts.Labels
#print axioms DiameterSix.Cuts.component_iff_label
#print axioms DiameterSix.Cuts.core_edges
#print axioms DiameterSix.Cuts.group.eq_1
#print axioms DiameterSix.Cuts.group.eq_2
#print axioms DiameterSix.Cuts.label
#print axioms DiameterSix.Cuts.label.eq_1
#print axioms DiameterSix.Cuts.label.eq_2
#print axioms DiameterSix.Cuts.label.match_1
#print axioms DiameterSix.Cuts.representative
#print axioms DiameterSix.Cuts.representative.eq_1
#print axioms DiameterSix.Cuts.representative.eq_2
#print axioms DiameterSix.Cuts.representative.eq_3
#print axioms DiameterSix.Cuts.representative.match_1
#print axioms DiameterSix.Cuts.retained
#print axioms DiameterSix.Cuts.retained.eq_1
#print axioms DiameterSix.Cuts.retainedEquiv
#print axioms DiameterSix.Cuts.sum_retained
#print axioms DiameterSix.Cuts.terminalEdge
#print axioms DiameterSix.Cuts.terminalEdge.eq_1
#print axioms DiameterSix.Cuts.trunk.eq_1
#print axioms DiameterSix.Cuts.trunkEdge
#print axioms DiameterSix.Cuts.trunkEdge.eq_1

-- DiameterSix.Reconstruction.CutsExcess
#print axioms DiameterSix.Cuts.bare_excess_except_one

-- DiameterSix.Reconstruction.CutsLeafy
#print axioms DiameterSix.Cuts.evalStars
#print axioms DiameterSix.Cuts.evalStars.eq_1
#print axioms DiameterSix.Cuts.eval_symbolicLeafyLayer
#print axioms DiameterSix.Cuts.leafyCentral
#print axioms DiameterSix.Cuts.leafyCentral.eq_1
#print axioms DiameterSix.Cuts.mixed_leafy_top
#print axioms DiameterSix.Cuts.starBlock_leafy
#print axioms DiameterSix.Cuts.symbolicLeafyLayer
#print axioms DiameterSix.Cuts.symbolicLeafyLayer.eq_1

-- DiameterSix.Reconstruction.CutsLeafyRecovery
#print axioms DiameterSix.Cuts.leafy_many_pools
#print axioms DiameterSix.Cuts.signature_bare_center_after_leafy
#print axioms DiameterSix.Cuts.signature_leafy_many

-- DiameterSix.Reconstruction.CutsLeafyTrees
#print axioms DiameterSix.Cuts.leafy_many_against_arbitrary

-- DiameterSix.Reconstruction.CutsLevels
#print axioms DiameterSix.Cuts.BareRoot
#print axioms DiameterSix.Cuts.digitsOfRows
#print axioms DiameterSix.Cuts.digitsOfRows.eq_1
#print axioms DiameterSix.Cuts.hubLeaves
#print axioms DiameterSix.Cuts.instDecidableEqWing
#print axioms DiameterSix.Cuts.observedDigits
#print axioms DiameterSix.Cuts.observedDigits.eq_1
#print axioms DiameterSix.Cuts.pruned_mixed_bare
#print axioms DiameterSix.Cuts.pruned_mixed_leafy
#print axioms DiameterSix.Cuts.terminalDigit

-- DiameterSix.Reconstruction.CutsMixedCoefficient
#print axioms DiameterSix.Cuts.armFactor
#print axioms DiameterSix.Cuts.armFactor.eq_1
#print axioms DiameterSix.Cuts.direct_fibre_coeff
#print axioms DiameterSix.Cuts.direct_fibre_degree
#print axioms DiameterSix.Cuts.mixed_core_top
#print axioms DiameterSix.Cuts.positiveWings
#print axioms DiameterSix.Cuts.positiveWings.eq_1

-- DiameterSix.Reconstruction.CutsMixedModel
#print axioms DiameterSix.Cuts.directAt
#print axioms DiameterSix.Cuts.fibreSum.eq_1
#print axioms DiameterSix.Cuts.fibreSumAt
#print axioms DiameterSix.Cuts.fibreSumAt.eq_1
#print axioms DiameterSix.Cuts.fibreSumAt_zero

-- DiameterSix.Reconstruction.CutsModel
#print axioms DiameterSix.Cuts.Fibre
#print axioms DiameterSix.Cuts.Group
#print axioms DiameterSix.Cuts.base
#print axioms DiameterSix.Cuts.base.match_1
#print axioms DiameterSix.Cuts.core
#print axioms DiameterSix.Cuts.fibreSum
#print axioms DiameterSix.Cuts.group
#print axioms DiameterSix.Cuts.group.match_1
#print axioms DiameterSix.Cuts.termSite
#print axioms DiameterSix.Cuts.trunk

-- DiameterSix.Reconstruction.CutsNormalize
#print axioms DiameterSix.Cuts.bareLine
#print axioms DiameterSix.Cuts.bareLine.eq_1
#print axioms DiameterSix.Cuts.mixed_bare_top
#print axioms DiameterSix.Cuts.normalized_mixed_top
#print axioms DiameterSix.Cuts.positiveProduct
#print axioms DiameterSix.Cuts.positiveProduct.eq_1
#print axioms DiameterSix.Cuts.split_roots

-- DiameterSix.Reconstruction.ExactDegree
#print axioms DiameterSix.classifiedTop_ne_zero
#print axioms DiameterSix.pruned_natDegree_at_centre
#print axioms DiameterSix.pruned_top_at_centre_ne_zero

-- DiameterSix.Reconstruction.FibreCoefficient
#print axioms DiameterSix.central_cut_lower
#print axioms DiameterSix.central_fibre_coeff
#print axioms DiameterSix.central_fibre_degree
#print axioms DiameterSix.cutTerm
#print axioms DiameterSix.isolated_term
#print axioms DiameterSix.term_bound
#print axioms DiameterSix.term_coeff
#print axioms DiameterSix.wing_cut_lower
#print axioms DiameterSix.wing_fibre_coeff
#print axioms DiameterSix.wing_fibre_degree

-- DiameterSix.Reconstruction.General
#print axioms DiameterSix.diameterSix_against_arbitrary
#print axioms DiameterSix.diameterSix_reconstruction
#print axioms DiameterSix.nonproper_centralSignature_eq
#print axioms DiameterSix.nonproper_signature_on_levels

-- DiameterSix.Reconstruction.Geometry
#print axioms DiameterSix.Geometry.BareRows
#print axioms DiameterSix.Geometry.bareLevels_iff_joint
#print axioms DiameterSix.Geometry.bareLevels_iff_no_leaf_at_pivot
#print axioms DiameterSix.Geometry.bareLevels_of_ordinaryCSFEq
#print axioms DiameterSix.Geometry.bareRows_iff_hubs
#print axioms DiameterSix.Geometry.cluster_at_wing
#print axioms DiameterSix.Geometry.coreDegree_cluster
#print axioms DiameterSix.Geometry.coreDegree_pivot
#print axioms DiameterSix.Geometry.leafCount_pos
#print axioms DiameterSix.Geometry.prunedDegree

-- DiameterSix.Reconstruction.GeometryArity
#print axioms DiameterSix.Geometry.BareWing
#print axioms DiameterSix.Geometry.bareArityBag
#print axioms DiameterSix.Geometry.bareEntry
#print axioms DiameterSix.Geometry.bareEntry.eq_1
#print axioms DiameterSix.Geometry.bareExcessPlusSum
#print axioms DiameterSix.Geometry.bareWingCount
#print axioms DiameterSix.Geometry.bareWingCount_eq
#print axioms DiameterSix.Geometry.bare_pool_sizes_from_joint
#print axioms DiameterSix.Geometry.coreDegree_centre
#print axioms DiameterSix.Geometry.coreDegree_wing

-- DiameterSix.Reconstruction.GeometryBase
#print axioms DiameterSix.Geometry.K
#print axioms DiameterSix.Geometry.L
#print axioms DiameterSix.Geometry.R
#print axioms DiameterSix.Geometry.V₁
#print axioms DiameterSix.Geometry.V₂
#print axioms DiameterSix.Geometry.V₃
#print axioms DiameterSix.Geometry.Wing
#print axioms DiameterSix.Geometry.adj_first
#print axioms DiameterSix.Geometry.adj_root
#print axioms DiameterSix.Geometry.adj_second
#print axioms DiameterSix.Geometry.bareModelIso
#print axioms DiameterSix.Geometry.card_gt_two
#print axioms DiameterSix.Geometry.clusterCases
#print axioms DiameterSix.Geometry.clusterVertex
#print axioms DiameterSix.Geometry.clusterVertex.eq_1
#print axioms DiameterSix.Geometry.clusterVertex.match_1
#print axioms DiameterSix.Geometry.cluster_nonleaf
#print axioms DiameterSix.Geometry.coreEquiv
#print axioms DiameterSix.Geometry.coreEquiv_val
#print axioms DiameterSix.Geometry.coreIso
#print axioms DiameterSix.Geometry.coreVertex
#print axioms DiameterSix.Geometry.coreVertex.eq_1
#print axioms DiameterSix.Geometry.coreVertex.eq_2
#print axioms DiameterSix.Geometry.coreVertex.match_1
#print axioms DiameterSix.Geometry.coreVertex_injective
#print axioms DiameterSix.Geometry.coreVertex_nonleaf
#print axioms DiameterSix.Geometry.coreVertex_surj
#print axioms DiameterSix.Geometry.deepCluster
#print axioms DiameterSix.Geometry.deepCluster.eq_1
#print axioms DiameterSix.Geometry.deep_has_child
#print axioms DiameterSix.Geometry.eligible_originalLeaf
#print axioms DiameterSix.Geometry.leafEquiv
#print axioms DiameterSix.Geometry.leaf_at_cluster
#print axioms DiameterSix.Geometry.leaf_first
#print axioms DiameterSix.Geometry.leaf_first.match_1
#print axioms DiameterSix.Geometry.leaf_second
#print axioms DiameterSix.Geometry.leaf_second.match_1
#print axioms DiameterSix.Geometry.leaf_third
#print axioms DiameterSix.Geometry.markedParent
#print axioms DiameterSix.Geometry.originalLeaf_eligible
#print axioms DiameterSix.Geometry.originalParent_eq
#print axioms DiameterSix.Geometry.parent_deep
#print axioms DiameterSix.Geometry.pivot
#print axioms DiameterSix.Geometry.pivot.eq_1
#print axioms DiameterSix.Geometry.pivot.eq_2
#print axioms DiameterSix.Geometry.pivot.match_1
#print axioms DiameterSix.Geometry.pivot_nonleaf
#print axioms DiameterSix.Geometry.root_not_leaf
#print axioms DiameterSix.Geometry.shallowCluster
#print axioms DiameterSix.Geometry.shallowCluster.eq_1
#print axioms DiameterSix.Geometry.site_deep
#print axioms DiameterSix.Geometry.site_shallow
#print axioms DiameterSix.Geometry.wing
#print axioms DiameterSix.Geometry.wingIndex
#print axioms DiameterSix.Geometry.wingIndex.eq_1
#print axioms DiameterSix.Geometry.wingIndex_wing
#print axioms DiameterSix.Geometry.wing_wingIndex

-- DiameterSix.Reconstruction.GeometryMarks
#print axioms DiameterSix.Geometry.bareVertices
#print axioms DiameterSix.Geometry.bareVertices.eq_1
#print axioms DiameterSix.Geometry.firstMarks
#print axioms DiameterSix.Geometry.firstMarks_of_ordinaryCSFEq
#print axioms DiameterSix.Geometry.innerEdges
#print axioms DiameterSix.Geometry.innerEdges.eq_1
#print axioms DiameterSix.Geometry.paintedTerm
#print axioms DiameterSix.Geometry.paintedTerm.eq_1
#print axioms DiameterSix.Geometry.paintedTerm_blocks
#print axioms DiameterSix.Geometry.pruned_first_marking

-- DiameterSix.Reconstruction.GeometryMixed
#print axioms DiameterSix.CoreTypesGraph.degreeLeaves.eq_1
#print axioms DiameterSix.CoreTypesGraph.jointTypes.eq_1
#print axioms DiameterSix.Geometry.clusterLeavesEquiv
#print axioms DiameterSix.Geometry.cluster_leafCount
#print axioms DiameterSix.Geometry.levelParent
#print axioms DiameterSix.Geometry.pool_from_joint
#print axioms DiameterSix.Geometry.terminalEntry
#print axioms DiameterSix.Geometry.terminalEntry.eq_1
#print axioms DiameterSix.Geometry.totalPool_of_ordinaryCSFEq

-- DiameterSix.Reconstruction.GeometryNeighbours
#print axioms DiameterSix.Geometry.degree_of_sole
#print axioms DiameterSix.Geometry.joint_moments_injective
#print axioms DiameterSix.Geometry.neighbourTypes
#print axioms DiameterSix.Geometry.neighbourTypes.eq_1
#print axioms DiameterSix.Geometry.sole_neighbourTypes
#print axioms DiameterSix.Geometry.sole_neighbour_measure

-- DiameterSix.Reconstruction.GeometryOneBare
#print axioms DiameterSix.Geometry.balance
#print axioms DiameterSix.Geometry.bareNeighbours
#print axioms DiameterSix.Geometry.bareNeighbours.eq_1
#print axioms DiameterSix.Geometry.blueBackground
#print axioms DiameterSix.Geometry.blue_one
#print axioms DiameterSix.Geometry.blue_pair
#print axioms DiameterSix.Geometry.firstMarks.eq_1
#print axioms DiameterSix.Geometry.innerEdges_compl_one
#print axioms DiameterSix.Geometry.innerEdges_compl_pair
#print axioms DiameterSix.Geometry.innerEdges_empty
#print axioms DiameterSix.Geometry.innerEdges_singleton
#print axioms DiameterSix.Geometry.jointWeight
#print axioms DiameterSix.Geometry.jointWeight.eq_1
#print axioms DiameterSix.Geometry.sample_empty
#print axioms DiameterSix.Geometry.sample_one_red
#print axioms DiameterSix.Geometry.sample_one_third
#print axioms DiameterSix.Geometry.sample_red_third
#print axioms DiameterSix.Geometry.sole_bare_firstMarks

-- DiameterSix.Reconstruction.GeometryPosition
#print axioms DiameterSix.Geometry.BareAt
#print axioms DiameterSix.Geometry.CentralBareEdge
#print axioms DiameterSix.Geometry.allLeafy_iff_bareCount_zero
#print axioms DiameterSix.Geometry.bareCentre_iff_centralBareEdge
#print axioms DiameterSix.Geometry.bareCentre_of_ordinaryCSFEq
#print axioms DiameterSix.Geometry.bareCount
#print axioms DiameterSix.Geometry.bareCount.eq_1
#print axioms DiameterSix.Geometry.bareCount_eq
#print axioms DiameterSix.Geometry.bareCount_eq_of_ordinaryCSFEq
#print axioms DiameterSix.Geometry.centralBareEdge_iff
#print axioms DiameterSix.Geometry.centralBareEdge_iff_coeff_pos
#print axioms DiameterSix.Geometry.centralBareEdge_of_ordinaryCSFEq
#print axioms DiameterSix.Geometry.cluster_leafCount_pos
#print axioms DiameterSix.Geometry.gradeSlice
#print axioms DiameterSix.Geometry.gradeSlice.eq_1
#print axioms DiameterSix.Geometry.markedCount
#print axioms DiameterSix.Geometry.markedCount.eq_1
#print axioms DiameterSix.Geometry.markedCount_eq_of_ordinaryCSFEq

-- DiameterSix.Reconstruction.GeometrySole
#print axioms DiameterSix.Geometry.centreBare_iff_of_csf
#print axioms DiameterSix.Geometry.nearbyHubs
#print axioms DiameterSix.Geometry.nearbyHubs.eq_1
#print axioms DiameterSix.Geometry.nearbyHubs.eq_2
#print axioms DiameterSix.Geometry.nearbyHubs.match_1
#print axioms DiameterSix.Geometry.pivotRow
#print axioms DiameterSix.Geometry.pivot_neighbourTypes
#print axioms DiameterSix.Geometry.sole_bare_vertex_of_site
#print axioms DiameterSix.Geometry.sole_centre_data
#print axioms DiameterSix.Geometry.sole_centre_status
#print axioms DiameterSix.Geometry.sole_leafy_centre_row
#print axioms DiameterSix.Geometry.sole_site_exists
#print axioms DiameterSix.Geometry.sole_terminal_parameters
#print axioms DiameterSix.LevelsMarkings.clusterParameter.eq_1

-- DiameterSix.Reconstruction.GeometrySoleRecovery
#print axioms DiameterSix.Geometry.bareWingPools_eq_of_sole
#print axioms DiameterSix.Geometry.sole_leafy_signature

-- DiameterSix.Reconstruction.GeometryUnrooted
#print axioms DiameterSix.Geometry.NoAdjacentOriginalLeaf
#print axioms DiameterSix.Geometry.bareAt_centreLevels_iff
#print axioms DiameterSix.Geometry.bareAt_iff_noAdjacentOriginalLeaf
#print axioms DiameterSix.Geometry.bareCentre_against_arbitrary
#print axioms DiameterSix.Geometry.levelsIso_centre
#print axioms DiameterSix.Geometry.noAdjacentOriginalLeaf_iso

-- DiameterSix.Reconstruction.GroupedCoefficient
#print axioms DiameterSix.Cuts.base.eq_1
#print axioms DiameterSix.Cuts.base.eq_2
#print axioms DiameterSix.StarBlocks.classifiedTop.eq_1
#print axioms DiameterSix.coeff_prod_bounds
#print axioms DiameterSix.group_some_iff
#print axioms DiameterSix.grouped_top
#print axioms DiameterSix.outside_sum
#print axioms DiameterSix.siteFamily
#print axioms DiameterSix.siteFamily.eq_1

-- DiameterSix.Reconstruction.ModelTop
#print axioms DiameterSix.model_top

-- DiameterSix.Reconstruction.Signature
#print axioms DiameterSix.Assembly.Parameters.signature.eq_1
#print axioms DiameterSix.CenterLeaf
#print axioms DiameterSix.WingLeaf
#print axioms DiameterSix.branch_eq_leaf_count_and_pool
#print axioms DiameterSix.parametersOfLevels
#print axioms DiameterSix.parametersOfLevels.eq_1
#print axioms DiameterSix.shallowPool.eq_1
#print axioms DiameterSix.signature_eq_of_bare
#print axioms DiameterSix.signature_eq_parameters
#print axioms DiameterSix.signature_from_bare_top
#print axioms DiameterSix.wingPool.eq_1

-- DiameterSix.Reconstruction.SignatureBase
#print axioms DiameterSix.BareLevels
#print axioms DiameterSix.Shallow
#print axioms DiameterSix.WingEnd
#print axioms DiameterSix.childCount
#print axioms DiameterSix.levelsClassifiedTop
#print axioms DiameterSix.shallowPool
#print axioms DiameterSix.sitePool
#print axioms DiameterSix.wingPool

-- DiameterSix.Reconstruction.SignatureFactor
#print axioms DiameterSix.LeafySource.forgetWing
#print axioms DiameterSix.LeafySource.forgetWing.eq_1
#print axioms DiameterSix.LeafySource.wings_of_leafy_evaluations

-- DiameterSix.Reconstruction.SignatureFibres
#print axioms DiameterSix.bag_reindex
#print axioms DiameterSix.centralPool_eq_shallowPool
#print axioms DiameterSix.deepPools_eq_wingPools
#print axioms DiameterSix.shallowEquivAt
#print axioms DiameterSix.sitePool.eq_1
#print axioms DiameterSix.sitePool_eq_wingPool
#print axioms DiameterSix.totalPool_eq_clusters
#print axioms DiameterSix.wingEquivAt

-- DiameterSix.Reconstruction.SignatureLeafy
#print axioms DiameterSix.LeafySource.actualModel
#print axioms DiameterSix.LeafySource.centerWeight
#print axioms DiameterSix.LeafySource.centerWeight.eq_1
#print axioms DiameterSix.LeafySource.countAt_eq_original
#print axioms DiameterSix.LeafySource.observable_eq_of_ordinaryCSFEq
#print axioms DiameterSix.LeafySource.order
#print axioms DiameterSix.LeafySource.order.eq_1
#print axioms DiameterSix.LeafySource.order_eq
#print axioms DiameterSix.LeafySource.weight
#print axioms DiameterSix.LeafySource.weight.eq_1
#print axioms DiameterSix.ThreeSpin.coreRole.eq_1
#print axioms DiameterSix.ThreeSpin.coreRole.eq_2
#print axioms DiameterSix.ThreeSpin.coreRole.eq_3
#print axioms DiameterSix.ThreeSpin.coreRole.eq_4

-- DiameterSix.Reconstruction.SignatureLeafyParameters
#print axioms DiameterSix.LeafySource.bareEquiv
#print axioms DiameterSix.LeafySource.bare_orders_from_pools
#print axioms DiameterSix.LeafySource.bare_parent_pools
#print axioms DiameterSix.LeafySource.center_leafCount
#print axioms DiameterSix.LeafySource.leafyEquiv
#print axioms DiameterSix.LeafySource.leafy_orders_from_parameters
#print axioms DiameterSix.LeafySource.leafy_parent_parameters
#print axioms DiameterSix.LeafySource.wing_leafCount
#print axioms DiameterSix.LeafySource.wing_orders

-- DiameterSix.Reconstruction.SignatureLeafyRecovery
#print axioms DiameterSix.LeafySource.signature_from_leafy_bare_pools

-- DiameterSix.Reconstruction.SignatureLeafyRows
#print axioms DiameterSix.LeafySource.center_of_known_bare
#print axioms DiameterSix.LeafySource.leafyResidual_of_known_bare
#print axioms DiameterSix.LeafySource.leafyRow
#print axioms DiameterSix.LeafySource.leafyRow.eq_1
#print axioms DiameterSix.LeafySource.leafy_types_from_joint
#print axioms DiameterSix.LeafySource.model_central_orders
#print axioms DiameterSix.LeafySource.orders_eq_geometric
#print axioms DiameterSix.LeafySource.site_orders

-- DiameterSix.Reconstruction.SignatureMixed
#print axioms DiameterSix.BareWing
#print axioms DiameterSix.LeafyWing
#print axioms DiameterSix.bareWingPools
#print axioms DiameterSix.bareWingPools.eq_1
#print axioms DiameterSix.deepPools_split
#print axioms DiameterSix.leafyWings
#print axioms DiameterSix.leafyWings.eq_1
#print axioms DiameterSix.signature_eq_mixed
#print axioms DiameterSix.signature_from_mixed_top
#print axioms DiameterSix.wingPool_ne_zero

-- DiameterSix.Reconstruction.SignaturePairComparison
#print axioms DiameterSix.Geometry.bare_coordinates
#print axioms DiameterSix.Geometry.evalResponse
#print axioms DiameterSix.Geometry.pairResponse
#print axioms DiameterSix.Geometry.pairResponse.eq_1
#print axioms DiameterSix.Geometry.pairResponse_eq
#print axioms DiameterSix.Geometry.rowFn
#print axioms DiameterSix.Geometry.sum_other_types
#print axioms DiameterSix.Geometry.sum_types

-- DiameterSix.Reconstruction.SignaturePairEdges
#print axioms DiameterSix.Geometry.card_as_sum
#print axioms DiameterSix.Geometry.inner_complement_degree
#print axioms DiameterSix.Geometry.inner_insert
#print axioms DiameterSix.Geometry.inner_insert.match_1

-- DiameterSix.Reconstruction.SignaturePairMarks
#print axioms DiameterSix.Geometry.OutsidePair
#print axioms DiameterSix.Geometry.adjacent_pair_firstMarks
#print axioms DiameterSix.Geometry.blueBackground.eq_1
#print axioms DiameterSix.Geometry.inner_adjacent
#print axioms DiameterSix.Geometry.outside_ne
#print axioms DiameterSix.Geometry.pairBaseline
#print axioms DiameterSix.Geometry.pairBaseline.eq_1
#print axioms DiameterSix.Geometry.pairBaseline_comm
#print axioms DiameterSix.Geometry.pairNeighbours
#print axioms DiameterSix.Geometry.pairNeighbours.eq_1
#print axioms DiameterSix.Geometry.sum_split_pair

-- DiameterSix.Reconstruction.SignaturePairOrientation
#print axioms DiameterSix.Geometry.centreExcess_of_single_bare_wing
#print axioms DiameterSix.Geometry.well_oriented_pair

-- DiameterSix.Reconstruction.SignaturePairShape
#print axioms DiameterSix.Geometry.PairShape
#print axioms DiameterSix.Geometry.PairShape.adj
#print axioms DiameterSix.Geometry.PairShape.atWing
#print axioms DiameterSix.Geometry.PairShape.casesOn
#print axioms DiameterSix.Geometry.PairShape.mk
#print axioms DiameterSix.Geometry.PairShape.noConfusion
#print axioms DiameterSix.Geometry.PairShape.noConfusionType
#print axioms DiameterSix.Geometry.PairShape.offCentre
#print axioms DiameterSix.Geometry.PairShape.other
#print axioms DiameterSix.Geometry.PairShape.positive
#print axioms DiameterSix.Geometry.PairShape.rec
#print axioms DiameterSix.Geometry.PairShape.recOn
#print axioms DiameterSix.Geometry.PairShape.separate
#print axioms DiameterSix.Geometry.all_deviation_near
#print axioms DiameterSix.Geometry.deviation_pos
#print axioms DiameterSix.Geometry.levelBarePair
#print axioms DiameterSix.Geometry.levelPairShape
#print axioms DiameterSix.Geometry.outsideDeviation
#print axioms DiameterSix.Geometry.pair_disjoint
#print axioms DiameterSix.Geometry.weight_near_pair
#print axioms DiameterSix.Geometry.zero_deviation_near

-- DiameterSix.Reconstruction.SignatureSource
#print axioms DiameterSix.LeafySource.BareIndex
#print axioms DiameterSix.LeafySource.LeafyIndex
#print axioms DiameterSix.LeafySource.bare_count
#print axioms DiameterSix.LeafySource.center_count
#print axioms DiameterSix.LeafySource.clusterParent
#print axioms DiameterSix.LeafySource.cluster_count
#print axioms DiameterSix.LeafySource.cluster_count_pos
#print axioms DiameterSix.LeafySource.countAt
#print axioms DiameterSix.LeafySource.count_leafParent
#print axioms DiameterSix.LeafySource.leafParent
#print axioms DiameterSix.LeafySource.leafy_count
#print axioms DiameterSix.LeafySource.liftIso
#print axioms DiameterSix.LeafySource.numberedCore
#print axioms DiameterSix.LeafySource.parentInCore
#print axioms DiameterSix.LeafySource.presentedIso
#print axioms DiameterSix.LeafySource.siteEquiv
#print axioms DiameterSix.LeafySource.siteEquiv.eq_1

-- DiameterSix.Reconstruction.SlopeData
#print axioms DiameterSix.Slope.Wing
#print axioms DiameterSix.Slope.actualDirect
#print axioms DiameterSix.Slope.actualExcess
#print axioms DiameterSix.Slope.actualPool
#print axioms DiameterSix.Slope.actualWings
#print axioms DiameterSix.Slope.actual_twoProducts_eq
#print axioms DiameterSix.Slope.branch
#print axioms DiameterSix.Slope.digits
#print axioms DiameterSix.Slope.digits.eq_1
#print axioms DiameterSix.Slope.presentCount
#print axioms DiameterSix.Slope.product
#print axioms DiameterSix.Slope.twoProducts
#print axioms DiameterSix.Slope.wingType
#print axioms DiameterSix.Slope.wings
#print axioms DiameterSix.Slope.wings.eq_1

-- DiameterSix.Reconstruction.SlopeField
#print axioms DiameterSix.Slope.PoleField
#print axioms DiameterSix.Slope.pole
#print axioms DiameterSix.Slope.resonant_iff
#print axioms DiameterSix.Slope.slopeEmbed
#print axioms DiameterSix.Slope.slopeEmbed.eq_1
#print axioms DiameterSix.Slope.slopeEmbed_X
#print axioms DiameterSix.Slope.z_pow_ne_one

-- DiameterSix.Reconstruction.SlopeGeometry
#print axioms DiameterSix.Slope.actualDirect_eq
#print axioms DiameterSix.Slope.actualExcess.eq_1
#print axioms DiameterSix.Slope.actualExcess_eq
#print axioms DiameterSix.Slope.actualPool_eq
#print axioms DiameterSix.Slope.actualWings_eq
#print axioms DiameterSix.Slope.actualWings_pos
#print axioms DiameterSix.Slope.all_actual_pools
#print axioms DiameterSix.Slope.encodeWing
#print axioms DiameterSix.Slope.encodeWing_injective
#print axioms DiameterSix.Slope.geometric_digits
#print axioms DiameterSix.Slope.hubEntry
#print axioms DiameterSix.Slope.hubEntry.eq_1
#print axioms DiameterSix.Slope.hubs_from_joint
#print axioms DiameterSix.Slope.positive_actual

-- DiameterSix.Reconstruction.SlopeLayer
#print axioms DiameterSix.Slope.local_measurement
#print axioms DiameterSix.Slope.mon
#print axioms DiameterSix.Slope.mon.eq_1
#print axioms DiameterSix.Slope.outsideConstant
#print axioms DiameterSix.Slope.outsideConstant.eq_1
#print axioms DiameterSix.Slope.rootAt
#print axioms DiameterSix.Slope.scale
#print axioms DiameterSix.Slope.scale.eq_1

-- DiameterSix.Reconstruction.SlopeObservation
#print axioms DiameterSix.Slope.JetField
#print axioms DiameterSix.Slope.normalized_eq_of_measurements
#print axioms DiameterSix.Slope.variableX.eq_1

-- DiameterSix.Reconstruction.SlopeRecovery
#print axioms DiameterSix.Slope.recover_positive

-- DiameterSix.Reconstruction.SlopeSeries
#print axioms DiameterSix.Slope.PC
#print axioms DiameterSix.Slope.Series
#print axioms DiameterSix.Slope.T
#print axioms DiameterSix.Slope.branch.eq_1
#print axioms DiameterSix.Slope.clusterRatio
#print axioms DiameterSix.Slope.clusterRatio.eq_1
#print axioms DiameterSix.Slope.const
#print axioms DiameterSix.Slope.constantEta
#print axioms DiameterSix.Slope.denominator_ne
#print axioms DiameterSix.Slope.eta_times_x
#print axioms DiameterSix.Slope.leftFactor
#print axioms DiameterSix.Slope.leftFactor.eq_1
#print axioms DiameterSix.Slope.normalized
#print axioms DiameterSix.Slope.normalized.eq_1
#print axioms DiameterSix.Slope.pert
#print axioms DiameterSix.Slope.poolRatio
#print axioms DiameterSix.Slope.poolRatio.eq_1
#print axioms DiameterSix.Slope.product.eq_1
#print axioms DiameterSix.Slope.ratio_jet
#print axioms DiameterSix.Slope.residue
#print axioms DiameterSix.Slope.totalPool
#print axioms DiameterSix.Slope.totalPool.eq_1
#print axioms DiameterSix.Slope.twoProducts.eq_1
#print axioms DiameterSix.Slope.twoProducts_normalized
#print axioms DiameterSix.Slope.variableEta
#print axioms DiameterSix.Slope.variableEta.eq_1
#print axioms DiameterSix.Slope.variableX

-- DiameterSix.Reconstruction.SlopeSlice
#print axioms DiameterSix.Slope.Kind
#print axioms DiameterSix.Slope.instCharZeroPoleField
#print axioms DiameterSix.Slope.recover_slice
#print axioms DiameterSix.Slope.residue.eq_1
#print axioms DiameterSix.Slope.rootAt.eq_1
#print axioms DiameterSix.Slope.slice
#print axioms DiameterSix.Slope.slice.eq_1
#print axioms DiameterSix.Slope.wingType.eq_1

-- DiameterSix.Reconstruction.StarFactors
#print axioms DiameterSix.StarRing
#print axioms DiameterSix.TauRing
#print axioms DiameterSix.gradedSlot
#print axioms DiameterSix.gradedSlot.eq_1
#print axioms DiameterSix.gradedSlot_add_two
#print axioms DiameterSix.gradedSlot_one
#print axioms DiameterSix.rho
#print axioms DiameterSix.singletonStar
#print axioms DiameterSix.slot_nonzero
#print axioms DiameterSix.slot_succ
#print axioms DiameterSix.starBlock_central
#print axioms DiameterSix.starBlock_degree
#print axioms DiameterSix.starBlock_isolated
#print axioms DiameterSix.starBlock_terminal
#print axioms DiameterSix.starBlock_with_root

-- DiameterSix.Reconstruction.StarTransport
#print axioms DiameterSix.graded_pruned_eq_of_csf
#print axioms DiameterSix.pruned_eq_model

-- DiameterSix.Reconstruction.TwoColour
#print axioms DiameterSix.Graph.vertexSpinEval.eq_1
#print axioms DiameterSix.TwoColour.activity
#print axioms DiameterSix.TwoColour.activity.eq_1
#print axioms DiameterSix.TwoColour.core_eq_measurement
#print axioms DiameterSix.TwoColour.countAt
#print axioms DiameterSix.TwoColour.countAt.eq_1
#print axioms DiameterSix.TwoColour.increment
#print axioms DiameterSix.TwoColour.increment.eq_1
#print axioms DiameterSix.TwoColour.measurement
#print axioms DiameterSix.TwoColour.original_eq_measurement
#print axioms DiameterSix.TwoColour.prunedActivity
#print axioms DiameterSix.TwoColour.prunedActivity.eq_1
#print axioms DiameterSix.TwoColour.spin_eq_pruned
#print axioms DiameterSix.TwoColour.terminal
#print axioms DiameterSix.TwoColour.terminal.eq_1

-- DiameterSix.Reconstruction.TwoColourLevels
#print axioms DiameterSix.TwoColour.levelMeasurement
#print axioms DiameterSix.TwoColour.level_measurement_eq

-- DiameterSix.Reduction
#print axioms DiameterSix.DiameterSixReconstruction
#print axioms DiameterSix.centralSignature
#print axioms DiameterSix.diameterSix_of_bare_signature_recovery
#print axioms DiameterSix.diameterSix_of_signature_recovery
#print axioms DiameterSix.iso_of_centralSignature_eq

-- DiameterSix.RootPaths
#print axioms DiameterSix.RootPaths.entry
#print axioms DiameterSix.RootPaths.entry.eq_1
#print axioms DiameterSix.RootPaths.entry.eq_2
#print axioms DiameterSix.RootPaths.entry.match_1
#print axioms DiameterSix.RootPaths.steiner_bound_and_saturation
#print axioms DiameterSix.RootPaths.steiner_card_of_mark_paths
#print axioms DiameterSix.RootPaths.steiner_eq_root_paths
#print axioms DiameterSix.RootPaths.steiner_saturation_disjoint
#print axioms DiameterSix.RootPaths.steiner_subset_root_paths

-- DiameterSix.Series
#print axioms DiameterSix.Series.PS
#print axioms DiameterSix.Series.bare_last_elementary_unique
#print axioms DiameterSix.Series.bare_wing_series_multiset
#print axioms DiameterSix.Series.cancel_at_precision
#print axioms DiameterSix.Series.elementary
#print axioms DiameterSix.Series.elementary.eq_1
#print axioms DiameterSix.Series.last_elementary_unique
#print axioms DiameterSix.Series.mul_substitute_injective
#print axioms DiameterSix.Series.multiset_eq_of_elementary
#print axioms DiameterSix.Series.negativeExp
#print axioms DiameterSix.Series.normApprox
#print axioms DiameterSix.Series.normApprox.eq_1
#print axioms DiameterSix.Series.normApprox_representation
#print axioms DiameterSix.Series.normApprox_symmetric
#print axioms DiameterSix.Series.one_sub_negativeExp
#print axioms DiameterSix.Series.partialSubst
#print axioms DiameterSix.Series.partialSubst.eq_1
#print axioms DiameterSix.Series.phiCoeff
#print axioms DiameterSix.Series.phiCoeff.eq_1
#print axioms DiameterSix.Series.substitute
#print axioms DiameterSix.Series.substitute.eq_1
#print axioms DiameterSix.Series.substitute_mod

-- DiameterSix.Spin
#print axioms DiameterSix.Graph.spinEval
#print axioms DiameterSix.Graph.spinEval_cutShapes
#print axioms DiameterSix.Graph.spinEval_eq_of_ordinaryCSFEq
#print axioms DiameterSix.Graph.spin_components
#print axioms DiameterSix.Graph.spin_spectral_substitution
#print axioms DiameterSix.Graph.sum_leaf_activity
#print axioms DiameterSix.Graph.sum_pendant_activities
#print axioms DiameterSix.Graph.sum_pendant_spectral

-- DiameterSix.SpinLeaves
#print axioms DiameterSix.Graph.CoreVertices
#print axioms DiameterSix.Graph.OriginalLeaves
#print axioms DiameterSix.Graph.attachLeaves
#print axioms DiameterSix.Graph.attachLeaves.eq_1
#print axioms DiameterSix.Graph.attachLeaves.match_1
#print axioms DiameterSix.Graph.attachLeaves_isTree
#print axioms DiameterSix.Graph.chromaticEval_iso
#print axioms DiameterSix.Graph.ordinaryCSFEq_of_iso
#print axioms DiameterSix.Graph.originalLeaf
#print axioms DiameterSix.Graph.originalParent
#print axioms DiameterSix.Graph.prunedGraph
#print axioms DiameterSix.Graph.pruningIso
#print axioms DiameterSix.Graph.spin_attachLeaves
#print axioms DiameterSix.Graph.spin_attachLeaves_spectral
#print axioms DiameterSix.Graph.spin_prune_original
#print axioms DiameterSix.Graph.vertexSpinEval
#print axioms DiameterSix.Graph.vertexSpin_attachLeaves

-- DiameterSix.StarBlocks
#print axioms DiameterSix.StarBlocks.Rho
#print axioms DiameterSix.StarBlocks.Star
#print axioms DiameterSix.StarBlocks.bareBlock
#print axioms DiameterSix.StarBlocks.bareBlock.eq_1
#print axioms DiameterSix.StarBlocks.bareBlock_binomial
#print axioms DiameterSix.StarBlocks.center_surplus_from_blocks
#print axioms DiameterSix.StarBlocks.classifiedTop
#print axioms DiameterSix.StarBlocks.classifiedTop_eq
#print axioms DiameterSix.StarBlocks.recover_bare_from_blocks
#print axioms DiameterSix.StarBlocks.slot
#print axioms DiameterSix.StarBlocks.slot.eq_1

-- DiameterSix.StarGrade
#print axioms DiameterSix.CoreStarDegree.block.eq_1
#print axioms DiameterSix.CoreStarDegree.mass.eq_1
#print axioms DiameterSix.StarGrade.bare_edge_degree
#print axioms DiameterSix.StarGrade.graded
#print axioms DiameterSix.StarGrade.graded.eq_1
#print axioms DiameterSix.StarGrade.graded_upper
#print axioms DiameterSix.StarGrade.leafCount
#print axioms DiameterSix.StarGrade.leafCount.eq_1
#print axioms DiameterSix.StarGrade.no_bare_edge_degree
#print axioms DiameterSix.StarGrade.zero_slice_attained

-- DiameterSix.StarLayer
#print axioms DiameterSix.StarLayer.newtonForm
#print axioms DiameterSix.StarLayer.newton_coefficients_unique
#print axioms DiameterSix.StarLayer.recover_pools_from_top_and_steiner
#print axioms DiameterSix.StarLayer.starMoments_from_top
#print axioms DiameterSix.StarLayer.topStarLayer

-- DiameterSix.StarSpin
#print axioms DiameterSix.Assembly.Levels.graph.eq_1
#print axioms DiameterSix.Graph.absorbedActivity
#print axioms DiameterSix.Graph.branchResponse
#print axioms DiameterSix.Graph.branchResponse.eq_1
#print axioms DiameterSix.Graph.centralStar
#print axioms DiameterSix.Graph.centralStar.eq_1
#print axioms DiameterSix.Graph.centreProducts_of_ordinaryCSFEq
#print axioms DiameterSix.Graph.shellGraph
#print axioms DiameterSix.Graph.shellGraph.eq_1
#print axioms DiameterSix.Graph.shellGraphIso
#print axioms DiameterSix.Graph.shellSpinProduct
#print axioms DiameterSix.Graph.spin_shellGraph
#print axioms DiameterSix.Graph.spin_treeCentre
#print axioms DiameterSix.Graph.vertexSpin_absorbLeaves
#print axioms DiameterSix.Graph.vertexSpin_centralStar
#print axioms DiameterSix.Graph.vertexSpin_twoLevel

-- DiameterSix.StarTransform
#print axioms DiameterSix.StarTransform.block
#print axioms DiameterSix.StarTransform.block.eq_1
#print axioms DiameterSix.StarTransform.block_change_of_coordinates
#print axioms DiameterSix.StarTransform.block_from_pendant_cuts
#print axioms DiameterSix.StarTransform.block_from_stars
#print axioms DiameterSix.StarTransform.ordinary_block_eq_star_block
#print axioms DiameterSix.StarTransform.star
#print axioms DiameterSix.StarTransform.star.eq_1
#print axioms DiameterSix.StarTransform.starVariable
#print axioms DiameterSix.StarTransform.starVariable.eq_1

-- DiameterSix.Steiner
#print axioms DiameterSix.Graph.count_together_cuts
#print axioms DiameterSix.Graph.steinerCount
#print axioms DiameterSix.Graph.steinerCount.eq_1
#print axioms DiameterSix.Graph.steinerCount_eq_of_csfInPowerSums_eq
#print axioms DiameterSix.Graph.steinerCount_eq_of_signedPowerCoeff_eq
#print axioms DiameterSix.Graph.steinerEdges
#print axioms DiameterSix.Graph.steiner_moment
#print axioms DiameterSix.Graph.together
#print axioms DiameterSix.Graph.together_delete_iff

-- DiameterSix.ThreeSource
#print axioms DiameterSix.ThreeSpin.CoreVertices
#print axioms DiameterSix.ThreeSpin.LeafyModel
#print axioms DiameterSix.ThreeSpin.LeafyModel.bare
#print axioms DiameterSix.ThreeSpin.LeafyModel.bare.eq_1
#print axioms DiameterSix.ThreeSpin.LeafyModel.casesOn
#print axioms DiameterSix.ThreeSpin.LeafyModel.centerExcess
#print axioms DiameterSix.ThreeSpin.LeafyModel.centerWeight
#print axioms DiameterSix.ThreeSpin.LeafyModel.centralPool
#print axioms DiameterSix.ThreeSpin.LeafyModel.centralPool.eq_1
#print axioms DiameterSix.ThreeSpin.LeafyModel.degree
#print axioms DiameterSix.ThreeSpin.LeafyModel.graph
#print axioms DiameterSix.ThreeSpin.LeafyModel.leafParent
#print axioms DiameterSix.ThreeSpin.LeafyModel.leafy
#print axioms DiameterSix.ThreeSpin.LeafyModel.leafy.eq_1
#print axioms DiameterSix.ThreeSpin.LeafyModel.mk
#print axioms DiameterSix.ThreeSpin.LeafyModel.mk.inj
#print axioms DiameterSix.ThreeSpin.LeafyModel.mk.injEq
#print axioms DiameterSix.ThreeSpin.LeafyModel.mk.sizeOf_spec
#print axioms DiameterSix.ThreeSpin.LeafyModel.noConfusion
#print axioms DiameterSix.ThreeSpin.LeafyModel.noConfusionType
#print axioms DiameterSix.ThreeSpin.LeafyModel.nonemptyBare
#print axioms DiameterSix.ThreeSpin.LeafyModel.observable
#print axioms DiameterSix.ThreeSpin.LeafyModel.observable_of_ordinaryCSFEq
#print axioms DiameterSix.ThreeSpin.LeafyModel.orders
#print axioms DiameterSix.ThreeSpin.LeafyModel.parent
#print axioms DiameterSix.ThreeSpin.LeafyModel.rec
#print axioms DiameterSix.ThreeSpin.LeafyModel.recOn
#print axioms DiameterSix.ThreeSpin.LeafyModel.recover_center_of_ordinaryCSFEq
#print axioms DiameterSix.ThreeSpin.LeafyModel.roles
#print axioms DiameterSix.ThreeSpin.LeafyModel.spin_eq
#print axioms DiameterSix.ThreeSpin.LeafyModel.terminal_count
#print axioms DiameterSix.ThreeSpin.LeafyModel.weights
#print axioms DiameterSix.ThreeSpin.coreRole
#print axioms DiameterSix.ThreeSpin.coreRole.match_1
#print axioms DiameterSix.ThreeSpin.denominator
#print axioms DiameterSix.ThreeSpin.denominator.eq_1
#print axioms DiameterSix.ThreeSpin.leafCount
#print axioms DiameterSix.ThreeSpin.observation_of_ordinaryCSFEq
#print axioms DiameterSix.ThreeSpin.originalActivity
#print axioms DiameterSix.ThreeSpin.originalActivity.eq_1
#print axioms DiameterSix.ThreeSpin.original_leaf_transfers
#print axioms DiameterSix.ThreeSpin.original_spin_eq_observable
#print axioms DiameterSix.ThreeSpin.original_spin_pruned
#print axioms DiameterSix.ThreeSpin.presentedTree
#print axioms DiameterSix.ThreeSpin.presentedTree.eq_1
#print axioms DiameterSix.ThreeSpin.presentedTree_isTree
#print axioms DiameterSix.ThreeSpin.prunedActivity
#print axioms DiameterSix.ThreeSpin.prunedActivity.eq_1
#print axioms DiameterSix.ThreeSpin.realizesRoles
#print axioms DiameterSix.ThreeSpin.thirdIncrement
#print axioms DiameterSix.ThreeSpin.vertexScale

-- DiameterSix.ThreeSpin
#print axioms DiameterSix.ThreeSpin.Colour
#print axioms DiameterSix.ThreeSpin.activity
#print axioms DiameterSix.ThreeSpin.activity.eq_1
#print axioms DiameterSix.ThreeSpin.actualCore_eq_centerSum
#print axioms DiameterSix.ThreeSpin.actualCore_eq_observable
#print axioms DiameterSix.ThreeSpin.bare_blue
#print axioms DiameterSix.ThreeSpin.bare_red
#print axioms DiameterSix.ThreeSpin.centerSum
#print axioms DiameterSix.ThreeSpin.centerSum.eq_1
#print axioms DiameterSix.ThreeSpin.centerSum_eq_observable
#print axioms DiameterSix.ThreeSpin.centreObservable_products
#print axioms DiameterSix.ThreeSpin.coreActivity
#print axioms DiameterSix.ThreeSpin.coreActivity.eq_1
#print axioms DiameterSix.ThreeSpin.coreActivity.eq_2
#print axioms DiameterSix.ThreeSpin.coreActivity.eq_3
#print axioms DiameterSix.ThreeSpin.coreActivity.match_1
#print axioms DiameterSix.ThreeSpin.increments
#print axioms DiameterSix.ThreeSpin.increments.eq_1
#print axioms DiameterSix.ThreeSpin.leafy_blue
#print axioms DiameterSix.ThreeSpin.leafy_red
#print axioms DiameterSix.ThreeSpin.response_blue
#print axioms DiameterSix.ThreeSpin.response_red
#print axioms DiameterSix.ThreeSpin.response_third
#print axioms DiameterSix.ThreeSpin.rootActivity
#print axioms DiameterSix.ThreeSpin.rootActivity.eq_1
#print axioms DiameterSix.ThreeSpin.root_activity_colors
#print axioms DiameterSix.ThreeSpin.terminalPool
#print axioms DiameterSix.ThreeSpin.terminalPool.eq_1
#print axioms DiameterSix.ThreeSpin.terminal_transfers

-- DiameterSix.TwoBareWeights
#print axioms DiameterSix.TwoBareWeights.layer
#print axioms DiameterSix.TwoBareWeights.layer.eq_1
#print axioms DiameterSix.TwoBareWeights.pool
#print axioms DiameterSix.TwoBareWeights.pool.eq_1
#print axioms DiameterSix.TwoBareWeights.two_bare_centre_weight

-- DiameterSix.Types
#print axioms DiameterSix.Types.CoreType
#print axioms DiameterSix.Types.binomialProduct
#print axioms DiameterSix.Types.binomialProduct.eq_1
#print axioms DiameterSix.Types.binomialProduct_injective
#print axioms DiameterSix.Types.lowest_coefficient
#print axioms DiameterSix.Types.product_constant
#print axioms DiameterSix.Types.recover_core_types
#print axioms DiameterSix.Types.typeIndex
#print axioms DiameterSix.Types.typeIndex.eq_1
#print axioms DiameterSix.Types.typeIndex_injective
